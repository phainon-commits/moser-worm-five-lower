import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0029
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0029
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,10258,12,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-16337866894918832,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,14,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17079895101619143,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,15,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-5439393586742557,-3897361074330898),(-12872723122298114,-11832574634664384),(-7194516977970997,-5439393586742557),(-15107400610488069,-14042404502702241),(-2719696793371279,0),(-2152720621883098,-1199316507104107)]),((256,10258,16,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-10694312526988614,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,18,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-16687176170080853,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,19,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-16915035252795708,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,22,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12903797959726970,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-11205774447166064),(-2719696793371279,0),(-2152720621883098,0)]),((256,10258,23,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-2719696793371279,0),(-12817799382970524,-10763603109415486),(-4296110505914223,0),(-12916323731298583,-11236174104938785),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-19037877553598949,-16318180760227671),(-15067511688156493,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,1,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10225422953944712,-9687242798473938),(-19037877553598949,-16318180760227671),(-15528665878480425,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,2,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-10225422953944712),(-19037877553598949,-16318180760227671),(-15949704885627501,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,4,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9430655073592100),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,5,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8998568196127128),(-2719696793371279,0),(-2152720621883098,0)]),((256,10279,6,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9705849510406410),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L10258S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S12O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L10258S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S13O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S13O0.localLedger at h
  simp at h
theorem linksP256L10258S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S14O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L10258S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S15O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L10258S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S16O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L10258S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S17O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S17O0.localLedger at h
  simp at h
theorem linksP256L10258S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S18O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L10258S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S19O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L10258S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S22O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L10258S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10258S23O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10258S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L10279S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L10279S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L10279S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L10279S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L10279S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L10279S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10279S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10279S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0029
