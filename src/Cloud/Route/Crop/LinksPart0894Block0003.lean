import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0894Block0003
import Cloud.Route.Crop.Target0894
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0894Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((894,3196,2,0),[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,12091845063772254),(10878787173485113,16318180760227669),(12916323731298582,15609201769032855),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]),((894,3461,0,0),[(4716158501352293,5895198126690366),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12120512456984303),(8159090380113834,10878787173485113),(12916323731298582,16201101581434845),(5439393586742556,6799241983428195),(0,4305441243766194)]),((894,3461,2,0),[(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17087886288797949),(5439393586742556,8159090380113834),(0,4305441243766194)]),((894,3461,3,0),[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10125105092101049),(5439393586742556,10878787173485113),(9659151145438250,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]),((894,3461,4,0),[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,16118242554050632),(5439393586742556,8159090380113834),(0,4305441243766194)]),((894,3461,5,0),[(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,11381341333887596),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]),((894,3461,6,0),[(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10685852965448562),(10878787173485113,16318180760227669),(8997312232263047,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]),((894,3461,10,0),[(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,11904496039849582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]),((894,3461,11,0),[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10125105092101049),(10878787173485113,16318180760227669),(9763742022608362,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]),((894,3461,12,0),[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,16349484020229627),(5439393586742556,8159090380113834),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0894.rows batchQueries = true := by native_decide
theorem linksP894L3196S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3196S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3196S1O0.localLedger at h
  simp at h
theorem linksP894L3196S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3196S2O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3196S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP894L3196S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3196S3O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3196S3O0.localLedger at h
  simp at h
theorem linksP894L3196S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3196S4O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3196S4O0.localLedger at h
  simp at h
theorem linksP894L3196S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3196S5O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3196S5O0.localLedger at h
  simp at h
theorem linksP894L3461S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S0O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP894L3461S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S1O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S1O0.localLedger at h
  simp at h
theorem linksP894L3461S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S2O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP894L3461S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S3O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP894L3461S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S4O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP894L3461S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S5O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP894L3461S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S6O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP894L3461S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S9O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S9O0.localLedger at h
  simp at h
theorem linksP894L3461S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S10O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP894L3461S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S11O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP894L3461S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P894L3461S12O0.localLedger k = some b → Target0894.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P894L3461S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0894Block0003
