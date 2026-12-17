import BealWave14A.HarvestGlue
import BealWave14A.Community.HarvestStatements
import Conjectures.Erdos.Beal16SelbergPrimeFourthMoment
import Conjectures.Erdos.Beal16PastenSimplexDeterminant
import Conjectures.Erdos.Beal16EvDiscrepancySplitAndJetTranslationCore
import Conjectures.Erdos.Beal16DarmonCartanLagrangiansAndLocalDenominatorExclusion
import Conjectures.Erdos.Beal16RigidUnipotentPairDicksonCoverAnd2adicQ8
import Conjectures.Erdos.Beal16PastenManinGraphPropagationAndCyclicDivisorAvg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Discharged `CommunityHarvestBundle` for Manuscript 16 combining all 6 clean
non-shell community-proved modules stored verbatim under
`lean/Harvested/Conjectures/Erdos/Beal16*.lean`.
-/

namespace BealWave14A.Community

noncomputable section

/-- Typed bundle of all 6 clean non-shell community theorems integrated into Manuscript 16. -/
structure CommunityHarvestBundle : Prop where
  hSelberg : SelbergPrimeFourthMomentStmt
  hSimplex : PastenSimplexDeterminantStmt
  hEvCore : EvDiscrepancySplitAndJetTranslationCoreStmt
  hDarmonCartan : DarmonCartanLagrangiansAndLocalDenominatorExclusionStmt
  hRigidQ8 : RigidUnipotentPairDicksonCoverAnd2adicQ8Stmt
  hPastenManin : PastenManinGraphPropagationAndCyclicDivisorAvgStmt

/-- Direct 6-argument constructor assembling `CommunityHarvestBundle` from harvested proofs. -/
theorem CommunityHarvestBundle.ofTasks
    (t01 : SelbergPrimeFourthMomentStmt)
    (t02 : PastenSimplexDeterminantStmt)
    (t03 : EvDiscrepancySplitAndJetTranslationCoreStmt)
    (t04 : DarmonCartanLagrangiansAndLocalDenominatorExclusionStmt)
    (t05 : RigidUnipotentPairDicksonCoverAnd2adicQ8Stmt)
    (t06 : PastenManinGraphPropagationAndCyclicDivisorAvgStmt) :
    CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04, t05, t06⟩

/-- Discharged bundle instantiating all 6 statements verbatim from the harvested proofs. -/
theorem harvestedCommunityBundle : CommunityHarvestBundle :=
  CommunityHarvestBundle.ofTasks
    Conjectures.Erdos.Beal16SelbergPrimeFourthMoment
    Conjectures.Erdos.Beal16PastenSimplexDeterminant
    Conjectures.Erdos.Beal16EvDiscrepancySplitAndJetTranslationCore
    Conjectures.Erdos.Beal16DarmonCartanLagrangiansAndLocalDenominatorExclusion
    Conjectures.Erdos.Beal16RigidUnipotentPairDicksonCoverAnd2adicQ8
    Conjectures.Erdos.Beal16PastenManinGraphPropagationAndCyclicDivisorAvg

/-- Definitional bridge from `CommunityHarvestBundle` to `SelbergPrimeFourthMomentProp`. -/
theorem glue_selberg_prime_fourth_moment (B : CommunityHarvestBundle) :
    BealWave14A.SelbergPrimeFourthMomentProp :=
  B.hSelberg

/-- Definitional bridge from `CommunityHarvestBundle` to `PastenSimplexDeterminantProp`. -/
theorem glue_pasten_simplex_determinant (B : CommunityHarvestBundle) :
    BealWave14A.PastenSimplexDeterminantProp :=
  B.hSimplex

end
end BealWave14A.Community
