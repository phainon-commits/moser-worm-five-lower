import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0020
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0020
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,8971,2,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-10878787173485114,-6179854540772542),(-15746443383213433,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8971,3,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-16206306301452205,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8971,5,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-10878787173485114,-8159090380113836),(-16508073417219881,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8976,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16928770150795277),(-12916323731298583,-12378143575827809),(-18443203163538528,-16318180760227671),(-16115307648245467,-13473821086579044),(-2719696793371279,-506131819946465),(-3351397257552148,-2152720621883098)]),((256,8976,1,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16292314966271816,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8976,2,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17216981791972540,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8976,3,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17149581280237283,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8976,4,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12504920986202199,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-9289667185097490),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8976,5,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12376358709223489,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-9409752606713578),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8976,8,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9539890783273897),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8976,9,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11791196281864046,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10712783050068356),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8976,10,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16177264208751158,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8976,11,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16177264208751158,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8976,12,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11259881053377265,-10763603109415486),(-19805490169350396,-16537731602349951),(-13284001928332753,-12916323731298583),(-2719696793371279,0),(-3858622191200169,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L8971S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8971S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8971S0O0.localLedger at h
  simp at h
theorem linksP256L8971S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8971S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8971S1O0.localLedger at h
  simp at h
theorem linksP256L8971S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8971S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8971S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L8971S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8971S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8971S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L8971S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8971S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8971S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L8976S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8976S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8976S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L8976S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8976S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8976S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L8976S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8976S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8976S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L8976S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8976S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8976S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L8976S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8976S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8976S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L8976S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8976S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8976S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L8976S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8976S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8976S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L8976S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8976S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8976S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L8976S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8976S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8976S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L8976S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8976S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8976S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L8976S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8976S12O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8976S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0020
