import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0031
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0031
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,10280,4,0),[(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-16752515114050685,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,10280,6,0),[(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-10273814672372762),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,10280,7,0),[(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16882850007842727,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,10280,8,0),[(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-15877281959587801,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,10280,9,0),[(58951981266903670,61310060517579817),(162707468296654125,169781706048682566),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-15644397580264741,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,10280,11,0),[(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-9623569826078262),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,10280,12,0),[(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-9742427386291943),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,10288,0,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-15550954733468236,-13598483966856393),(-10225422953944712,-9687242798473938),(-10878787173485114,-8926400353970323),(-13987139930954853,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10288,1,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-14544765548752703,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10288,2,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-16770181474380964,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10288,3,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030335507034689),(-10878787173485114,-7256463450413521),(-14959451237833455,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10288,4,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-9599189859711469),(-2719696793371279,0),(-2152720621883098,0)]),((256,10288,5,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-9320277971620742),(-2719696793371279,0),(-2152720621883098,0)]),((256,10302,0,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-8159090380113836,-5439393586742557),(-14832289039906903,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L10280S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L10280S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S5O0.localLedger at h
  simp at h
theorem linksP256L10280S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L10280S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L10280S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L10280S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L10280S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S10O0.localLedger at h
  simp at h
theorem linksP256L10280S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L10280S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S12O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L10288S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10288S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10288S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L10288S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10288S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10288S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L10288S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10288S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10288S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L10288S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10288S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10288S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L10288S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10288S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10288S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L10288S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10288S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10288S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L10302S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10302S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10302S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0031
