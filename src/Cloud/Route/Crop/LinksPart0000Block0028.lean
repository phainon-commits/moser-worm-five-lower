import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0028
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0028
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,10093,7,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8980859321816367),(-2719696793371279,0),(-2152720621883098,0)]),((0,10093,8,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9044146786083939),(-2719696793371279,0),(-2152720621883098,0)]),((0,10093,9,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-21231499146721884,-16318180760227671),(-12916323731298583,-10392824994685804),(-2719696793371279,0),(-2152720621883098,0)]),((0,10093,12,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8818651192453528),(-2719696793371279,0),(-2152720621883098,0)]),((0,10094,0,0),[(60131020892241743,61310060517579817),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8998418316331530),(-19037877553598949,-16318180760227671),(-14544900296453554,-12916323731298583),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]),((0,10094,4,0),[(58951981266903670,61310060517579817),(31834069884127981,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8766258836404491),(-16318180760227671,-13598483966856393),(-14811816756864787,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,10104,0,0),[(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]),((0,10111,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-9295544923043164),(-9149062643003164,-8610882487532389),(-12493827719600060,-10878787173485114),(-12035828210743109,-10518362293866801),(-2719696793371279,0),(-2152720621883098,0)]),((0,10111,1,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-9096791343712109),(-9687242798473938,-9149062643003164),(-12654673960435582,-10878787173485114),(-12495651497305160,-10777546253861824),(-2719696793371279,0),(-2152720621883098,0)]),((0,10111,2,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8845277194026483),(-10763603109415486,-10225422953944712),(-12911920291726925,-10878787173485114),(-12916323731298583,-11330999016388937),(-2719696793371279,0),(-2152720621883098,0)]),((0,10127,0,0),[(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-10323217358845165),(-2719696793371279,0),(-2152720621883098,0)]),((0,10127,1,0),[(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10686587952907748),(-2719696793371279,0),(-2152720621883098,0)]),((0,10133,0,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-11462568977342791,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10133,3,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12330764987171931,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10133,5,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-12309054754664243,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10140,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-11254999151381195,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L10093S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10093S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10093S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L10093S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10093S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10093S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L10093S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10093S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10093S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L10093S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10093S12O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10093S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L10094S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10094S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10094S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L10094S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10094S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10094S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L10104S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10104S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10104S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L10111S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10111S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10111S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L10111S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10111S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10111S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L10111S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10111S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10111S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L10127S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10127S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10127S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L10127S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10127S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10127S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L10133S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10133S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10133S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L10133S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10133S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10133S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L10133S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10133S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10133S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP0L10140S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10140S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10140S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0028
