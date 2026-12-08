import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0027
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0027
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,10227,26,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12764256267144701,-10763603109415486),(-20205003411430522,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-299278246469606)]),((256,10227,32,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10916510765115849),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,33,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-15091531366553096,-10878787173485114),(-12916323731298583,-11069794561457091),(-2719696793371279,0),(-2152720621883098,0)]),((256,10235,1,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-14713731959860359,-13598483966856393),(-11741331706213859,-11301783264886261),(-10878787173485114,-9755197433107345),(-13902371377328635,-13229948644741140),(-2719696793371279,0),(-2152720621883098,-784998311752948)]),((256,10235,2,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-14545784443132399,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-638232845368377)]),((256,10235,3,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16594097214134241,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10235,4,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10486957432657251),(-2719696793371279,0),(-2152720621883098,0)]),((256,10235,5,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-17757725036063243,-16318180760227671),(-12916323731298583,-11695343829122912),(-10878787173485114,-9737167902503115),(-14734177581592681,-14060887996148910),(-2719696793371279,0),(-2152720621883098,-1362707101585108)]),((256,10235,6,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16635624726154239,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10235,9,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16638525044314265,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10235,10,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-11061142606140957),(-2719696793371279,0),(-2152720621883098,0)]),((256,10235,11,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-11061142606140957),(-2719696793371279,0),(-2152720621883098,0)]),((256,10242,1,0),[(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-12689042550487912,-11839963420357035),(-8159090380113836,-5439393586742557),(-14951137232633359,-13007220783297726),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L10227S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S26O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L10227S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S27O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S27O0.localLedger at h
  simp at h
theorem linksP256L10227S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S32O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L10227S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S33O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L10235S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10235S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10235S0O0.localLedger at h
  simp at h
theorem linksP256L10235S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10235S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10235S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L10235S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10235S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10235S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L10235S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10235S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10235S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L10235S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10235S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10235S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L10235S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10235S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10235S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L10235S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10235S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10235S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L10235S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10235S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10235S8O0.localLedger at h
  simp at h
theorem linksP256L10235S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10235S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10235S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L10235S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10235S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10235S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L10235S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10235S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10235S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L10242S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10242S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10242S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0027
