import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0026
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0026
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,10013,28,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9687801244827730),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,29,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10398633557341201),(-2719696793371279,0),(-2152720621883098,0)]),((0,10013,30,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10398633557341201),(-2719696793371279,0),(-2152720621883098,0)]),((0,10022,1,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-12769528721300457,-10878787173485114),(-11839963420357035,-11301783264886261),(-10878787173485114,-8873984218915253),(-14091391416857047,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-371466985328683)]),((0,10022,2,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13568893155576747,-10878787173485114),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-14565441754785946,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-593552813609219)]),((0,10022,4,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5739204338832103),(-15965961078842457,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,10022,5,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]),((0,10030,1,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-9441867235224402),(-11839963420357035,-11301783264886261),(-12320457148344805,-10878787173485114),(-13879197655086037,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-640234605330751)]),((0,10030,5,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-15826172949288579,-10878787173485114),(-12916323731298583,-10604388252508981),(-2719696793371279,0),(-2152720621883098,0)]),((0,10030,6,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-15738451475458686,-10878787173485114),(-12916323731298583,-10719844694284072),(-2719696793371279,0),(-2152720621883098,0)]),((0,10048,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-13868097182724495,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L10013S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S28O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L10013S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S29O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L10013S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10013S30O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10013S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L10022S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10022S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10022S0O0.localLedger at h
  simp at h
theorem linksP0L10022S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10022S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10022S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L10022S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10022S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10022S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L10022S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10022S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10022S3O0.localLedger at h
  simp at h
theorem linksP0L10022S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10022S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10022S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L10022S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10022S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10022S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L10030S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10030S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10030S0O0.localLedger at h
  simp at h
theorem linksP0L10030S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10030S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10030S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L10030S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10030S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10030S2O0.localLedger at h
  simp at h
theorem linksP0L10030S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10030S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10030S4O0.localLedger at h
  simp at h
theorem linksP0L10030S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10030S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10030S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L10030S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10030S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10030S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L10048S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10048S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10048S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0026
