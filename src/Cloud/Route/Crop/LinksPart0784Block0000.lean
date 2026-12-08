import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0000
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,348,0,0),[(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-4432609926876210),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,679924198342819),(-2152720621883098,-1076360310941549)]),((784,348,2,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-7272791701222517,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4862820424592433),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((784,398,0,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-12276432120115452,-8610882487532389),(-10878787173485114,-5439393586742557),(-12475780895173261,-8610882487532389),(0,679924198342819),(-1076360310941549,0)]),((784,398,1,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-12218484844142031,-8610882487532389),(-10878787173485114,-5439393586742557),(-11984295501790945,-8610882487532389),(0,679924198342819),(-1076360310941549,0)]),((784,398,6,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-4380140469201552),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]),((784,413,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-13454503886769358,-12916323731298583),(-8159090380113836,-5439393586742557),(-12916323731298583,-9358893636265668),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,413,1,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-14641381091414697,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,413,2,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-14897766334457287,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,413,4,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-14897766334457287,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,413,6,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-14897766334457287,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,413,8,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-14897766334457287,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,413,10,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-14641381091414697,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,413,11,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-14641381091414697,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,413,12,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-14880262103713593,-12916323731298583),(-10878787173485114,-5439393586742557),(-16822852693318927,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,413,13,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-14781374585111583,-12916323731298583),(-8919642072225506,-5439393586742557),(-15629323131592006,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,413,14,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-14897766334457287,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L348S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L348S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L348S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L348S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L348S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L348S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L398S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L398S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L398S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L398S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L398S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L398S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L398S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L398S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L398S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L413S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L413S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L413S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L413S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L413S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L413S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S8O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L413S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S10O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L413S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S11O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L413S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S12O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L413S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S13O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L413S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S14O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0000
