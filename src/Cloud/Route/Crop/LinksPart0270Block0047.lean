import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0047
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0047
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,10064,12,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-12918559768513574,-12238635570170754),(9078649403261180,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,10064,14,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(9687242798473936,10600316998445839),(-12918559768513574,-12238635570170754),(9588642069096197,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((270,10064,16,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(9687242798473936,10600289616560105),(-12918559768513574,-12238635570170754),(9588692509412024,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4101994553335449)]),((270,10064,17,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(8861371978230794,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((270,10069,3,0),[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(169790749983450,2152720621883097)]),((270,10069,4,0),[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(145055539678050,2152720621883097)]),((270,10081,2,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(8610882487532388,9562047052288680),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(1159862092064580,2152720621883097)]),((270,10084,6,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(189506428288167,2152720621883097)]),((270,10084,7,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(99231233325570,2152720621883097)]),((270,10084,8,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(187154468418769,2152720621883097)]),((270,10084,9,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(97308016140698,2152720621883097)]),((270,10084,10,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(508194108287830,2152720621883097)]),((270,10084,11,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(880923542664059,2152720621883097)]),((270,10088,10,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(369767867261269,2152720621883097)]),((270,10088,14,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(368539285282922,2152720621883097)]),((270,10088,17,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(449887264920160,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L10064S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10064S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10064S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L10064S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10064S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10064S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L10064S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10064S16O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10064S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L10064S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10064S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10064S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L10069S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10069S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10069S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L10069S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10069S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10069S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L10081S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10081S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10081S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L10084S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10084S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10084S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L10084S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10084S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10084S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L10084S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10084S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10084S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L10084S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10084S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10084S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L10084S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10084S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10084S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L10084S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10084S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10084S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L10088S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10088S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10088S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L10088S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10088S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10088S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L10088S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10088S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10088S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0047
