import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0051
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0051
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,12379,8,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,12379,9,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-10878787173485114,-8159090380113836),(373258337116,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]),((270,12379,10,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-10878787173485114,-8159090380113836),(358126242368,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,12379,11,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-8159090380113836,-5439393586742557),(373488200841447,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,12379,12,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,4175102026518510)]),((270,12379,13,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-5439393586742557,-2719696793371279),(227261725260280,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]),((270,12504,3,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8263340785152118),(-2719696793371279,0),(0,2152720621883097)]),((270,12567,2,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8530319215094224),(-2719696793371279,0),(0,2152720621883097)]),((270,12634,0,0),[(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2959990855089258,3229080932824645),(-6799241983428197,-5439393586742557),(2179279609893596,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]),((270,12821,4,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(2152720621883097,4061163838249798),(-5439393586742557,-2719696793371279),(599996924244031,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,12976,1,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4059605953066698),(-10878787173485114,-8159090380113836),(1431756291071953,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((270,12976,2,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,2965207464609635),(-10878787173485114,-8159090380113836),(2836049991904171,4305441243766194),(-2719696793371279,-1359848396685640),(0,1970727638925265)]),((270,12987,0,0),[(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2959990855089258,3229080932824645),(-8159090380113836,-5439393586742557),(2439201439651567,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,13544,1,0),[(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-9518938776799475),(8610882487532388,9149062643003162),(-4079545190056918,-2719696793371279),(11547229444577,2152720621883097)]),((270,13566,0,0),[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(5381801554707742,5919981710178516),(-8159090380113836,-6799241983428197),(6189071787913903,6458161865649291),(-5439393586742557,-2719696793371279),(127829451247343,2152720621883097)]),((270,13566,5,0),[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-6799241983428197,-5439393586742557),(5381801554707742,6458161865649291),(-2719696793371279,0),(31976277930270,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L12379S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12379S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12379S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L12379S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12379S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12379S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L12379S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12379S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12379S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L12379S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12379S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12379S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L12379S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12379S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12379S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L12379S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12379S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12379S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L12504S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12504S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12504S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L12567S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12567S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12567S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L12634S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12634S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12634S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L12821S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12821S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12821S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L12976S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12976S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12976S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L12976S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12976S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12976S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L12987S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12987S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12987S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L13544S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13544S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13544S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L13566S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13566S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13566S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L13566S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13566S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13566S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0051
