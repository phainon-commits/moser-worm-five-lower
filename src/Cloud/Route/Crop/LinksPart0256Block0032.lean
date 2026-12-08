import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0032
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0032
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,10302,1,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-10878787173485114,-8159090380113836),(-14931466230036945,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10302,2,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-15400453080832799,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10302,3,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-16795810198852433,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10302,4,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-16528802945872713,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10302,5,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-16809661109578404,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10302,6,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-9018632633186990),(-2719696793371279,0),(-2152720621883098,0)]),((256,10302,7,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8689578747709030),(-2719696793371279,0),(-2152720621883098,0)]),((256,10302,8,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-5439393586742557,-1056160405604896),(-15532445299287714,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10302,9,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-16619654601587613,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10302,10,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-9295727949332020),(-2719696793371279,0),(-2152720621883098,0)]),((256,10313,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-11838941643673577,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((256,10313,1,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-12247776256118449,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((256,10345,0,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-12916323731298583,-10292858773901046),(-2719696793371279,0),(-2152720621883098,0)]),((256,10357,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6725745579381315),(-2719696793371279,0),(-2152720621883098,0)]),((256,10357,1,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]),((256,10364,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-10759789100963058,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L10302S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10302S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10302S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L10302S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10302S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10302S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L10302S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10302S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10302S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L10302S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10302S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10302S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L10302S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10302S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10302S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L10302S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10302S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10302S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L10302S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10302S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10302S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L10302S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10302S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10302S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L10302S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10302S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10302S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L10302S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10302S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10302S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L10313S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10313S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10313S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L10313S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10313S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10313S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L10345S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10345S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10345S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L10357S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10357S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10357S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L10357S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10357S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10357S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP256L10364S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10364S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10364S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0032
