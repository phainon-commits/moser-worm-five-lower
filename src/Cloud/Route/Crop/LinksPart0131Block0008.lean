import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0008
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,2385,5,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-21757574346970227,-19037877553598949),(-11828669113067530,-8658050668013675),(-5439393586742557,-2719696793371279),(0,1119646028256073)]),((131,2385,8,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-11330416791029112,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2385,9,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12825761026535775,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2385,10,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12133856082248247,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2385,11,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21427183793122864,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-10960818259113831,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1971722033722988)]),((131,2385,14,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8362350801663993,-6458161865649292),(-20520279164352489,-16318180760227671),(-12629205203822877,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1673539062682758)]),((131,2385,16,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2385,20,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12105708944865151,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2385,23,0),[(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-11830172234479161,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2385,24,0),[(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12613669586548299,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L2385S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L2385S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S6O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S6O0.localLedger at h
  simp at h
theorem linksP131L2385S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S8O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L2385S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S9O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L2385S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S10O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L2385S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S11O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L2385S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S12O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S12O0.localLedger at h
  simp at h
theorem linksP131L2385S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S13O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S13O0.localLedger at h
  simp at h
theorem linksP131L2385S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S14O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L2385S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S15O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S15O0.localLedger at h
  simp at h
theorem linksP131L2385S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S16O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP131L2385S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S17O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S17O0.localLedger at h
  simp at h
theorem linksP131L2385S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S20O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP131L2385S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S22O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S22O0.localLedger at h
  simp at h
theorem linksP131L2385S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S23O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP131L2385S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S24O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0008
