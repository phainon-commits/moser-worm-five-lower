import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0002
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,2369,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-8510731078730954,-4972487038686577),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2369,1,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-8549322243793906,-5529879910455684),(-5439393586742557,-2719696793371279),(0,1720236707074977)]),((643,2369,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-8377458396829985,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4543816411754944),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2369,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7314461887278710,-6458161865649292),(-19703011300261536,-16318180760227671),(-8610882487532389,-5341640254670703),(-5439393586742557,-2719696793371279),(0,1824040715318195)]),((643,2460,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2167313725827658),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2460,5,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2438552921305226),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2460,6,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-5898788851196023,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2311343885942549),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2460,7,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2438554362457107),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2467,0,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-6436554675501079,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2467,1,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-2709793557934675),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2487,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-7276162555471611,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2487,1,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2093174387897974),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2500,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-2841708674763969),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2500,1,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-2639106499335349),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2500,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-2639106499335349),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L2369S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2369S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2369S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L2369S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2369S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2369S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L2369S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2369S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2369S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L2369S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2369S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2369S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L2369S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2369S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2369S5O0.localLedger at h
  simp at h
theorem linksP643L2460S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2460S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2460S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L2460S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2460S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2460S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L2460S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2460S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2460S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L2460S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2460S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2460S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L2467S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2467S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2467S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L2467S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2467S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2467S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L2487S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2487S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2487S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L2487S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2487S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2487S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L2500S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2500S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2500S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L2500S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2500S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2500S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP643L2500S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2500S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2500S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0002
