import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0030
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0030
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,10279,7,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16133390501469285,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,8,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-20510310716793282,-16318180760227671),(-10763603109415486,-8922965368462535),(-13598483966856393,-10878787173485114),(-14892427587315017,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,11,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8723171277473572),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,12,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8764099990887115),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,13,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9112610147331255),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,14,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16416359952680288,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,15,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-19935119619296807,-16318180760227671),(-10763603109415486,-9114113268742886),(-13598483966856393,-10878787173485114),(-14846025379058353,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,16,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-19294436095155200,-16318180760227671),(-10763603109415486,-9388772317633495),(-16318180760227671,-13598483966856393),(-14514785986753223,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,18,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8684093723650863),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,21,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16310430245412951,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,22,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16810391053006008,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,23,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9310208643429882),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,24,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9160730929205724),(-2719696793371279,0),(-2152720621883098,0)]),((256,10280,1,0),[(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16600918185985871,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,10280,2,0),[(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-15711796650848117,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,10280,3,0),[(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-9061266229275470),(-2719696793371279,-1359848396685640),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L10279S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L10279S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L10279S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L10279S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S12O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L10279S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S13O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L10279S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S14O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L10279S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S15O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L10279S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S16O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L10279S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S18O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L10279S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S21O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L10279S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S22O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L10279S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S23O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L10279S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S24O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L10280S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L10280S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP256L10280S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10280S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10280S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0030
