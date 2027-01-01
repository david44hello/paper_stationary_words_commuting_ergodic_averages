-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import StationaryWords.MonomialBlock
public import StationaryWords.MonomialFaces
public import StationaryWords.MonomialNil
public import StationaryWords.MonomialEmpirical
public import StationaryWords.FaceCriterion
public import StationaryWords.FaceEnumeration
@[expose] public section

noncomputable section
namespace StationaryWords.Words.Grids
open Set MeasureTheory Filter Topology

open scoped Classical ENNReal
universe u

/-- Theorem 6.6, with both recurrence and the nilsequence
Wiener–Wintner theorem made explicit. -/
theorem modulatedpairs (hfk : Recurrence.{u}) (hww : NilWW) :
    claimModulatedpairs.{u} := by
  intro Y _ k R X B γ hk hi h
  have hmono (l : Monomial) :
      ∀ᵐ y ∂X.μ.restrict B, Converges (testSeq (monoTest R l) (X.word y)) := by
    apply (gridmultipliers hfk X B γ hk hi).1
    intro δ hδ
    obtain ⟨D,hD,hbound⟩ := monomial_block (R := R) l
    obtain ⟨ε,he,hle,m,L,hm,hL,P,hp,hs,hn,hz⟩ := h (δ/D) (by positivity)
    obtain ⟨a,ha⟩ := lists_faces hk hm
    obtain ⟨F,hF,haF⟩ := mono_faces (L := L) (R := R) (ε := D*ε) l a ha (monoSeq l '' P)
    refine ⟨D*ε, mul_pos hD he, (mul_comm D ε).trans_lt ((lt_div_iff₀ hD).mp hle),
      m,L,1,hm,hL,le_rfl,a,_,F,ha,mono_multipliers hww hp hs hn l,
      Set.mem_insert _ _,hF,?_⟩
    intro κ hκ
    filter_upwards [hz κ hκ] with z hpair
    obtain ⟨i,v,hiv,c,hc,hbe⟩ := hpair
    exact haF z ⟨i,v,hiv,_,⟨c,hc,rfl⟩,hbound hL he (hn c hc).2 hbe⟩
  filter_upwards [ae_all_iff.mpr hmono] with y hy
  exact empirical_of_monomials _ hy

end StationaryWords.Words.Grids
