import OMAStatements.S_mo_419265

/-! The regular and adjoint actions for the left coideal question MO 419265. -/

-- Credit: @Orion258

open Algebra Coalgebra Bialgebra HopfAlgebra WithConv
open scoped BigOperators TensorProduct RingTheory.LinearMap

namespace Mo419265

noncomputable section

universe u

variable {k : Type*} {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

private abbrev Conv := WithConv (H →ₗ[k] H)

private def leftComp (a : H) (f : Conv (k := k) (H := H)) : Conv (k := k) (H := H) :=
  toConv (((Algebra.lmul k H) a).comp f.ofConv)

private theorem leftComp_mul (a : H) (f g : Conv (k := k) (H := H)) :
    leftComp a f * g = leftComp a (f * g) := by
  ext h
  change (leftComp a f * g) h = a * (f * g) h
  simp only [(Repr.arbitrary k h).convMul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change a * f _ * g _ = a * (f _ * g _)
  exact mul_assoc _ _ _

private def adjointValue (a : H) : Conv (k := k) (H := H) :=
  toConv LinearMap.id * leftComp a (toConv (antipode k))

private theorem adjointValue_apply (a h : H) :
    adjointValue (k := k) a h =
      ∑ i ∈ (Repr.arbitrary k h).index,
        (Repr.arbitrary k h).left i * a * antipode k ((Repr.arbitrary k h).right i) := by
  rw [adjointValue, (Repr.arbitrary k h).convMul_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (mul_assoc _ _ _).symm

private theorem adjointValue_mul (a b : H) :
    adjointValue (k := k) a * adjointValue b = adjointValue (a * b) := by
  let I : Conv (k := k) (H := H) := toConv LinearMap.id
  let S : Conv (k := k) (H := H) := toConv (antipode k)
  change (I * leftComp a S) * (I * leftComp b S) = I * leftComp (a * b) S
  have hSI : S * I = 1 := LinearMap.antipode_mul_id
  have hcompose : leftComp a (leftComp b S) = leftComp (a * b) S := by
    ext h
    exact (mul_assoc _ _ _).symm
  calc
    (I * leftComp a S) * (I * leftComp b S) = I * ((leftComp a S * I) * leftComp b S) := by
      simp only [mul_assoc]
    _ = I * (leftComp a 1 * leftComp b S) := by rw [leftComp_mul, hSI]
    _ = I * leftComp a (leftComp b S) := by rw [leftComp_mul, one_mul]
    _ = I * leftComp (a * b) S := by rw [hcompose]

private def rightRegular : Hᵐᵒᵖ →ₐ[k] Module.End k H where
  toFun b := (LinearMap.mul k H).flip b.unop
  map_one' := by ext v; simp
  map_mul' a b := by ext v; simp [mul_assoc]
  map_zero' := by ext v; simp
  map_add' a b := by ext v; simp
  commutes' r := by
    ext v
    change v * algebraMap k H r = r • v
    rw [Algebra.smul_def]
    exact (Algebra.commutes r v).symm

private def tensorAction : H ⊗[k] H →ₐ[k] Module.End k H :=
  Algebra.TensorProduct.lift (Algebra.lmul k H)
    ((rightRegular (k := k)).comp (antipodeAlgHomOp k H)) (by
      intro a b
      show _ * _ = _ * _
      ext v
      change a * (v * antipode k b) = (a * v) * antipode k b
      exact (mul_assoc _ _ _).symm)

private def representation : H →ₐ[k] Module.End k H :=
  (tensorAction (k := k)).comp (comulAlgHom k H)

private theorem representation_apply (h v : H) :
    representation (k := k) h v = adjointValue (k := k) v h := by
  rw [adjointValue_apply]
  change tensorAction (k := k) (comul h) v = _
  rw [← (Repr.arbitrary k h).eq, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensorAction, Algebra.TensorProduct.lift_tmul]
  exact (mul_assoc _ _ _).symm

private theorem representation_apply_one (h : H) :
    representation (k := k) h 1 = algebraMap k H (counit (R := k) h) := by
  rw [representation_apply, adjointValue_apply]
  simpa only [mul_one] using sum_mul_antipode_eq_algebraMap_counit (Repr.arbitrary k h)

private def adj (h a : H) : H :=
  ∑ i ∈ (Repr.arbitrary k h).index,
    (Repr.arbitrary k h).left i * a * antipode k ((Repr.arbitrary k h).right i)

private theorem compatible (A : Subalgebra k H)
    (stable : ∀ (h : H) (a : A), adj (k := k) h (a : H) ∈ A)
    (h : H) (a : A) (v : H) :
    representation (k := k) h (((Algebra.lmul k H).comp A.val) a v) =
      ∑ i ∈ (Repr.arbitrary k h).index,
        ((Algebra.lmul k H).comp A.val) ⟨_, stable ((Repr.arbitrary k h).left i) a⟩
          (representation (k := k) ((Repr.arbitrary k h).right i) v) := by
  have e := congrArg (fun f : Conv (k := k) (H := H) => f h) (adjointValue_mul (k := k) (a : H) v)
  rw [(Repr.arbitrary k h).convMul_apply] at e
  change representation (k := k) h ((a : H) * v) =
    ∑ i ∈ (Repr.arbitrary k h).index,
      adj (k := k) ((Repr.arbitrary k h).left i) (a : H) *
        representation (k := k) ((Repr.arbitrary k h).right i) v
  simp only [representation_apply, adj, ← adjointValue_apply]
  exact e.symm

theorem scalar_criterion (A : Subalgebra k H)
    (stable : ∀ (h : H) (a : A), adj (k := k) h (a : H) ∈ A) :
    (∀ (V : Type u) [AddCommGroup V] [Module k V]
       (p : A →ₐ[k] Module.End k V) (q : H →ₐ[k] Module.End k V),
       (∀ (h : H) (a : A) (v : V), q h (p a v) =
         ∑ i ∈ (Repr.arbitrary k h).index,
           p ⟨_, stable ((Repr.arbitrary k h).left i) a⟩ (q ((Repr.arbitrary k h).right i) v)) →
       ∀ a : A, p a = q (a : H)) ↔ A = ⊥ := by
  constructor
  · intro agrees
    apply le_antisymm ?_ bot_le
    intro a ha
    let a' : A := ⟨a, ha⟩
    have e := congrArg (fun f : Module.End k H => f 1)
      (agrees H ((Algebra.lmul k H).comp A.val) (representation (k := k)) (compatible A stable) a')
    change a * 1 = representation (k := k) a 1 at e
    rw [mul_one, representation_apply_one] at e
    change a ∈ Set.range (algebraMap k H)
    exact ⟨_, e.symm⟩
  · rintro rfl V _ _ p q _ a
    have haRange : (a : H) ∈ Set.range (algebraMap k H) := a.property
    obtain ⟨r, hr⟩ := haRange
    have ha : algebraMap k (⊥ : Subalgebra k H) r = a := Subtype.ext hr
    rw [← ha, p.commutes]
    change algebraMap k (Module.End k V) r = q (algebraMap k H r)
    rw [q.commutes]

end

end Mo419265

theorem OMA.solution : type_of% @OMA.S_mo_419265.main := by
  intro k H _ _ _ A _ stable
  exact Mo419265.scalar_criterion A stable
