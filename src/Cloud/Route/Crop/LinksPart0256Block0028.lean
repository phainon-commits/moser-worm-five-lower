import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0028
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0028
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,10242,3,0),[(58951981266903670,61310060517579817),(162707468296654125,169781706048682566),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-15585910592911976,-13189098474105099),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((256,10251,1,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-14865233051325103,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-251793012574552)]),((256,10251,2,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-16165365338247675,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,0,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-15893987792189554,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,1,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-8159090380113836,-5439393586742557),(-16122341189999509,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,2,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-8159090380113836,-5439393586742557),(-16294897510442135,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,3,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-15873911105338706,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,4,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-16306020320657830,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,5,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-16669849921594433,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,9,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-11061142606140957),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,10,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-9773028805327971,-5439393586742557),(-12916323731298583,-11090544266236252),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,11,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-5439393586742557,-1007396149415668),(-15698645419360254,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-1295595540801)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L10242S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10242S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10242S2O0.localLedger at h
  simp at h
theorem linksP256L10242S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10242S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10242S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L10242S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10242S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10242S4O0.localLedger at h
  simp at h
theorem linksP256L10251S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10251S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10251S0O0.localLedger at h
  simp at h
theorem linksP256L10251S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10251S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10251S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L10251S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10251S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10251S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L10251S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10251S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10251S3O0.localLedger at h
  simp at h
theorem linksP256L10258S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L10258S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L10258S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L10258S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L10258S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L10258S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L10258S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L10258S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L10258S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0028
