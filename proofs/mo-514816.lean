import OMAStatements.S_mo_514816

/-!
A small separating family cannot distinguish the identity from the complement
involution on a sufficiently large chaotic groupoid. Exponentiable functors
from nonempty categories to that groupoid are surjective on objects.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_514816

open OMA.S_mo_514816

universe v

noncomputable section

/-- The groupoid with one arrow between any ordered pair of objects. -/
private structure Chaotic (I : Type v) where
  val : I

private instance {I : Type v} : Category.{v} (Chaotic I) where
  Hom _ _ := PUnit.{v+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private def chaoticMap {C : Cat.{v,v}} {I : Type v} (f : C → I) :
    C ⟶ Cat.of (Chaotic I) :=
  (show C ⥤ Chaotic I from
    { obj x := ⟨f x⟩
      map _ := PUnit.unit }).toCatHom

private theorem chaoticHom_ext {C : Cat.{v,v}} {I : Type v}
    {F G : C ⟶ Cat.of (Chaotic I)}
    (h : ∀ x : C, F.toFunctor.obj x = G.toFunctor.obj x) : F = G := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext h ?_
  intro i j a
  exact @Subsingleton.elim PUnit.{v+1} _ _ _

private abbrev Point : Cat.{v,v} := Cat.of (Discrete PUnit.{v+1})

private def pt : Point.{v} := Discrete.mk PUnit.unit

private abbrev Edge : Cat.{v,v} := Cat.of (ULift.{v} (Fin 2))

private def first : Edge.{v} := ⟨0⟩

private def last : Edge.{v} := ⟨1⟩

private def edge : (first : Edge.{v}) ⟶ last := by
  change (⟨0⟩ : ULift.{v} (Fin 2)) ⟶ ⟨1⟩
  exact homOfLE (by decide)

private def pointAt {D : Cat.{v,v}} (x : D) : Point.{v} ⟶ D :=
  ((Functor.const Point.{v}).obj x).toCatHom

private def edgeAt {D : Cat.{v,v}} {x y : D} (f : x ⟶ y) : Edge.{v} ⟶ D :=
  ((Monotone.functor (show Monotone (ULift.down : ULift.{v} (Fin 2) → Fin 2)
    from fun _ _ h => h)) ⋙ ComposableArrows.mk₁ f).toCatHom

@[simp] private theorem pointAt_obj {D : Cat.{v,v}} (x : D) (p : Point.{v}) :
    (pointAt x).toFunctor.obj p = x := rfl

@[simp] private theorem edgeAt_first {D : Cat.{v,v}} {x y : D} (f : x ⟶ y) :
    (edgeAt f).toFunctor.obj first = x := rfl

@[simp] private theorem edgeAt_last {D : Cat.{v,v}} {x y : D} (f : x ⟶ y) :
    (edgeAt f).toFunctor.obj last = y := rfl

private theorem pointHom_ext {D : Cat.{v,v}} {F G : Point.{v} ⟶ D}
    (h : F.toFunctor.obj pt = G.toFunctor.obj pt) : F = G := by
  have point_eq (p : Point.{v}) : p = pt := by
    obtain ⟨⟨⟩⟩ := p
    rfl
  apply Cat.Hom.ext
  have hobj (p : Point.{v}) : F.toFunctor.obj p = G.toFunctor.obj p := by
    simpa [point_eq p] using h
  refine CategoryTheory.Functor.ext hobj ?_
  intro i j f
  obtain rfl : i = pt := point_eq i
  obtain rfl : j = pt := point_eq j
  have hf : f = 𝟙 pt := by
    rcases f with ⟨⟨h⟩⟩
    rfl
  rw [hf, F.toFunctor.map_id, G.toFunctor.map_id, Category.id_comp, eqToHom_trans]
  all_goals rfl

private def pointOver {B : Cat.{v,v}} (x : B) : Over B := Over.mk (pointAt x)

private def edgeOver {B : Cat.{v,v}} {x y : B} (f : x ⟶ y) : Over B :=
  Over.mk (edgeAt f)

private def firstOver {B : Cat.{v,v}} {I : Type v} (hB : B = Cat.of (Chaotic I))
    {x y : B} (f : x ⟶ y) : pointOver x ⟶ edgeOver f := by
  subst B
  refine Over.homMk (pointAt first) ?_
  apply chaoticHom_ext
  intro p
  rfl

private def lastOver {B : Cat.{v,v}} {I : Type v} (hB : B = Cat.of (Chaotic I))
    {x y : B} (f : x ⟶ y) : pointOver y ⟶ edgeOver f := by
  subst B
  refine Over.homMk (pointAt last) ?_
  apply chaoticHom_ext
  intro p
  rfl

private abbrev Labels : Cat.{v,v} := Cat.of (Discrete (ULift.{v} Bool))

private def label (b : Bool) : Labels.{v} := Discrete.mk ⟨b⟩

private def labelConst (E : Cat.{v,v}) (b : Bool) : E ⟶ Labels.{v} :=
  ((Functor.const E).obj (label b)).toCatHom

private def labelTarget (A : Cat.{v,v}) : Over A :=
  Over.mk (prod.fst : A ⨯ Labels.{v} ⟶ A)

private def labelProjection (A : Cat.{v,v}) : (labelTarget A).left ⟶ Labels.{v} :=
  prod.snd

private def tagged {A : Cat.{v,v}} (X : Over A) (b : Bool) : X ⟶ labelTarget A :=
  Over.homMk (prod.lift X.hom (labelConst X.left b)) (by
    change prod.lift X.hom (labelConst X.left b) ≫ prod.fst = X.hom
    rw [prod.lift_fst])

@[simp] private theorem tagged_label {A : Cat.{v,v}} (X : Over A) (b : Bool) :
    (tagged X b).left ≫ labelProjection A = labelConst X.left b := by
  change prod.lift X.hom (labelConst X.left b) ≫ prod.snd = _
  rw [prod.lift_snd]

@[simp] private theorem precomp_tagged {A : Cat.{v,v}} {X Y : Over A}
    (f : X ⟶ Y) (b : Bool) : f ≫ tagged Y b = tagged X b := by
  ext1
  apply prod.hom_ext
  · change (f.left ≫ prod.lift Y.hom (labelConst Y.left b)) ≫ prod.fst =
      prod.lift X.hom (labelConst X.left b) ≫ prod.fst
    rw [Category.assoc, prod.lift_fst, prod.lift_fst, Over.w]
  · change (f.left ≫ prod.lift Y.hom (labelConst Y.left b)) ≫ prod.snd =
      prod.lift X.hom (labelConst X.left b) ≫ prod.snd
    rw [Category.assoc, prod.lift_snd, prod.lift_snd]
    rfl

private theorem empty_over_hom_ext {A : Cat.{v,v}} {X Y : Over A}
    (hX : IsEmpty X.left) (f g : X ⟶ Y) : f = g := by
  ext1
  apply Cat.Hom.ext
  let _ := hX
  refine CategoryTheory.Functor.ext (fun x => isEmptyElim x) ?_
  intro x
  exact isEmptyElim x

private theorem pullbackPoint_empty {A B : Cat.{v,v}} (F : A ⟶ B) (y : B)
    (hy : ¬ ∃ a : A, F.toFunctor.obj a = y) :
    IsEmpty ((Over.pullback F).obj (pointOver y)).left := by
  constructor
  intro z
  apply hy
  refine ⟨(pullback.snd (pointOver y).hom F).toFunctor.obj z, ?_⟩
  have hz := congrArg (fun f => (f : pullback (pointOver y).hom F ⟶ B).toFunctor.obj z)
    (pullback.condition (f := (pointOver y).hom) (g := F))
  exact hz.symm

private theorem edge_cases (t : Edge.{v}) : t = first ∨ t = last := by
  obtain ⟨t⟩ := t
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A nonempty exponentiable functor to a chaotic groupoid hits every object.
Otherwise, the right adjoint to pullback would join two distinct discrete labels
through the object whose inverse image is empty. -/
private theorem hits_every_object {I : Type v} {A : Cat.{v,v}}
    (F : A ⟶ Cat.of (Chaotic I)) (hF : IsExponentiableFunctor F)
    (hA : Nonempty A) : Function.Surjective F.toFunctor.obj := by
  intro y
  by_contra hy
  obtain ⟨a⟩ := hA
  let x := F.toFunctor.obj a
  let L := Over.pullback F
  change L.IsLeftAdjoint at hF
  obtain ⟨R, ⟨adj⟩⟩ := hF
  let T := R.obj (labelTarget A)
  let xy : x ⟶ y := PUnit.unit
  let yx : y ⟶ x := PUnit.unit
  let xx : x ⟶ x := PUnit.unit
  let u : edgeOver xy ⟶ T :=
    adj.homEquiv _ _ (tagged (L.obj (edgeOver xy)) false)
  let w : edgeOver yx ⟶ T :=
    adj.homEquiv _ _ (tagged (L.obj (edgeOver yx)) true)
  have same_middle :
      lastOver rfl xy ≫ u = firstOver rfl yx ≫ w := by
    apply (adj.homEquiv (pointOver y) (labelTarget A)).symm.injective
    exact empty_over_hom_ext (pullbackPoint_empty F y hy) _ _
  have same_middle_obj : u.left.toFunctor.obj last = w.left.toFunctor.obj first :=
    congrArg (fun k : pointOver y ⟶ T => k.left.toFunctor.obj pt) same_middle
  let g : u.left.toFunctor.obj first ⟶ w.left.toFunctor.obj last :=
    u.left.toFunctor.map edge ≫ eqToHom same_middle_obj ≫ w.left.toFunctor.map edge
  let diag : edgeOver xx ⟶ T := Over.homMk (edgeAt g) (by
    apply chaoticHom_ext
    intro t
    rcases edge_cases t with rfl | rfl
    · change T.hom.toFunctor.obj (u.left.toFunctor.obj first) = x
      have hu := congrArg (fun k => (k : Edge.{v} ⟶ Cat.of (Chaotic I)).toFunctor.obj first)
        (Over.w u)
      exact hu
    · change T.hom.toFunctor.obj (w.left.toFunctor.obj last) = x
      have hw := congrArg (fun k => (k : Edge.{v} ⟶ Cat.of (Chaotic I)).toFunctor.obj last)
        (Over.w w)
      exact hw)
  have first_agrees : firstOver rfl xx ≫ diag = firstOver rfl xy ≫ u := by
    ext1
    apply pointHom_ext
    rfl
  have last_agrees : lastOver rfl xx ≫ diag = lastOver rfl yx ≫ w := by
    ext1
    apply pointHom_ext
    rfl
  let h : L.obj (edgeOver xx) ⟶ labelTarget A := (adj.homEquiv _ _).symm diag
  have hfirst : L.map (firstOver rfl xx) ≫ h = tagged (L.obj (pointOver x)) false := by
    dsimp [h]
    rw [← adj.homEquiv_naturality_left_symm, first_agrees, adj.homEquiv_naturality_left_symm]
    simp [u]
  have hlast : L.map (lastOver rfl xx) ≫ h = tagged (L.obj (pointOver x)) true := by
    dsimp [h]
    rw [← adj.homEquiv_naturality_left_symm, last_agrees, adj.homEquiv_naturality_left_symm]
    simp [w]
  let W := edgeOver xx
  let P := pointOver x
  let constA : Edge.{v} ⟶ A := ((Functor.const Edge.{v}).obj a).toCatHom
  have edge_condition : 𝟙 Edge.{v} ≫ W.hom = constA ≫ F := by
    apply chaoticHom_ext
    intro t
    rcases edge_cases t with rfl | rfl <;> rfl
  let d : Edge.{v} ⟶ (L.obj W).left :=
    pullback.lift (𝟙 Edge.{v}) constA edge_condition
  let e : Point.{v} ⟶ (L.obj P).left :=
    pullback.lift (𝟙 Point.{v}) (pointAt a) (by
      apply chaoticHom_ext
      intro p
      rfl)
  have e_fst : e ≫ pullback.fst P.hom F = 𝟙 Point.{v} := pullback.lift_fst _ _ _
  have e_snd : e ≫ pullback.snd P.hom F = pointAt a := pullback.lift_snd _ _ _
  have d_fst : d ≫ pullback.fst W.hom F = 𝟙 Edge.{v} := pullback.lift_fst _ _ _
  have d_snd : d ≫ pullback.snd W.hom F = constA := pullback.lift_snd _ _ _
  have lift_endpoint (t : Edge.{v}) (i : P ⟶ W) (hi : i.left = pointAt t) :
      e ≫ (L.map i).left = pointAt t ≫ d := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      change e ≫ (L.map i).left ≫ pullback.fst W.hom F =
        pointAt t ≫ d ≫ pullback.fst W.hom F
      rw [show (L.map i).left ≫ pullback.fst W.hom F =
          pullback.fst P.hom F ≫ i.left by
        change pullback.lift _ _ _ ≫ _ = _
        rw [pullback.lift_fst]]
      rw [← Category.assoc, e_fst, d_fst]
      change 𝟙 Point.{v} ≫ (i.left : Point.{v} ⟶ Edge.{v}) =
        pointAt t ≫ 𝟙 Edge.{v}
      exact (Category.id_comp _).trans (hi.trans (Category.comp_id _).symm)
    · rw [Category.assoc, Category.assoc]
      change e ≫ (L.map i).left ≫ pullback.snd W.hom F =
        pointAt t ≫ d ≫ pullback.snd W.hom F
      rw [show (L.map i).left ≫ pullback.snd W.hom F = pullback.snd P.hom F by
        change pullback.lift _ _ _ ≫ _ = _
        rw [pullback.lift_snd]]
      rw [e_snd, d_snd]
      rfl
  let M : Edge.{v} ⟶ Labels.{v} := d ≫ h.left ≫ labelProjection A
  have endpoint_label (t : Edge.{v}) (b : Bool) (i : P ⟶ W)
      (hi : i.left = pointAt t) (hti : L.map i ≫ h = tagged (L.obj P) b) :
      M.toFunctor.obj t = label b := by
    have he : pointAt t ≫ M = e ≫ labelConst (L.obj P).left b := calc
      pointAt t ≫ M = (pointAt t ≫ d) ≫ h.left ≫ labelProjection A := by
        simp [M, Category.assoc]
      _ = e ≫ ((L.map i) ≫ h).left ≫ labelProjection A := by
        rw [← lift_endpoint t i hi]
        simp [Category.assoc]
      _ = _ := by rw [hti, tagged_label]
    exact congrArg (fun k : Point.{v} ⟶ Labels.{v} => k.toFunctor.obj pt) he
  have h₀ := endpoint_label first false (firstOver rfl xx) rfl hfirst
  have h₁ := endpoint_label last true (lastOver rfl xx) rfl hlast
  have hlabels := Discrete.eq_of_hom (M.toFunctor.map edge)
  rw [h₀, h₁] at hlabels
  exact Bool.false_ne_true (congrArg ULift.down hlabels)

private theorem exponentiable_of_iso {A B : Cat.{v,v}} (e : A ≅ B) :
    IsExponentiableFunctor e.hom := by
  let η : Over.pullback e.hom ≅ Over.map e.inv :=
    NatIso.ofComponents
      (fun X => Over.isoMk (asIso (pullback.fst X.hom e.hom)) (by
        change pullback.fst X.hom e.hom ≫ (X.hom ≫ e.inv) =
          pullback.snd X.hom e.hom
        rw [← Category.assoc, pullback.condition]
        simp))
      (by
        intro X Y f
        ext1
        change pullback.lift _ _ _ ≫ pullback.fst Y.hom e.hom =
          pullback.fst X.hom e.hom ≫ f.left
        rw [pullback.lift_fst])
  exact Functor.isLeftAdjoint_of_iso η.symm

private theorem no_presentability_of_surjectivity
    (hLift : ∀ {I : Type v} {C : Cat.{v,v}} (F : C ⟶ Cat.of (Chaotic I)),
      IsExponentiableFunctor F → Nonempty C → Function.Surjective F.toFunctor.obj) :
    ¬ IsLocallyPresentable.{v} CatExp.{v} := by
  intro h
  let _ := h
  obtain ⟨κ, hκ, hcat⟩ := IsLocallyPresentable.exists_cardinal CatExp.{v}
  let _ := hκ
  let _ := hcat
  obtain ⟨P, hsmall, hgen⟩ :=
    HasCardinalFilteredGenerator.exists_small_generator CatExp.{v} κ
  let _ := hsmall
  let AllObjects := Σ A : Subtype P, (A.val.of : Type v)
  let U := Option (Shrink.{v} AllObjects)
  let D : CatExp.{v} := ⟨Cat.of (Chaotic (Set U))⟩
  let flip : D.of ⟶ D.of := chaoticMap fun x => x.valᶜ
  have flip_flip : flip ≫ flip = 𝟙 D.of := by
    apply chaoticHom_ext
    intro x
    change Chaotic.mk x.valᶜᶜ = x
    rw [compl_compl]
    cases x
    rfl
  let e : D.of ≅ D.of := ⟨flip, flip, flip_flip, flip_flip⟩
  let g : D ⟶ D := ⟨flip, exponentiable_of_iso e⟩
  have hne : (𝟙 D : D ⟶ D) ≠ g := by
    intro he
    have he' := congrArg (fun f : D ⟶ D => (f.val.toFunctor.obj ⟨∅⟩).val) he
    change (∅ : Set U) = (∅ : Set U)ᶜ at he'
    have hm : (none : U) ∈ (∅ : Set U) := by
      rw [he']
      simp
    simp at hm
  apply hne
  apply hgen.isStrongGenerator.isSeparating
  intro A hA f
  apply Subtype.ext
  apply chaoticHom_ext
  intro a
  exfalso
  have hs := hLift f.val f.property ⟨a⟩
  have hsurj : Function.Surjective (fun x : A.of => (f.val.toFunctor.obj x).val) := by
    intro s
    obtain ⟨x, hx⟩ := hs ⟨s⟩
    exact ⟨x, congrArg Chaotic.val hx⟩
  let inject : A.of → U := fun x => some ((equivShrink AllObjects) ⟨⟨A, hA⟩, x⟩)
  have hinj : Function.Injective inject := by
    intro x y hxy
    have hz := (equivShrink AllObjects).injective (Option.some.inj hxy)
    injection hz
  have hbound := (Cardinal.mk_le_of_surjective hsurj).trans
    (Cardinal.mk_le_of_injective hinj)
  apply (not_lt_of_ge hbound)
  rw [Cardinal.mk_set]
  exact Cardinal.cantor _

theorem not_locally_presentable : ¬ IsLocallyPresentable.{v} CatExp.{v} :=
  no_presentability_of_surjectivity (fun F hF hA => hits_every_object F hF hA)

end
end OMA.P_mo_514816

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514816.main) := by
  intro h
  exact OMA.P_mo_514816.not_locally_presentable h.1
