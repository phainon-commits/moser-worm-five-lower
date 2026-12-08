import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0026
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0026
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,10227,6,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10544677006633512),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,7,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16437456975062711),(-11972798712662193,-10763603109415486),(-18942895196305824,-16318180760227671),(-12916323731298583,-11757956113734348),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,9,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16592026999457531,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,10,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8617601137600484),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,11,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-9352319821961588),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,13,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-16891532947924298,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,14,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9618669909683683),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,15,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-15783343356544316,-10878787173485114),(-12916323731298583,-10627641238105021),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,16,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10342325591632143),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,17,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12865875489136689,-10763603109415486),(-15035279605767388,-10878787173485114),(-12916323731298583,-11035322208469346),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,18,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16712776071514708,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,20,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15197261474284948,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,21,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12738620336913828,-10763603109415486),(-21757574346970227,-16318180760227671),(-15242352234330122,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,23,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16445353766793329,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,24,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16232713968515224,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L10227S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L10227S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L10227S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L10227S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L10227S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L10227S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S13O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L10227S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S14O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L10227S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S15O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L10227S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S16O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L10227S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S17O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L10227S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S18O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L10227S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S20O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L10227S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S21O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L10227S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S23O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L10227S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S24O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP256L10227S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S25O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S25O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0026
