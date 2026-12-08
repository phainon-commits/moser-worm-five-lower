import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0015
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,6865,6,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-11137888987822933),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((256,6865,7,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11263583372558932),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((256,6887,0,0),[(63668139768255964,66026219018932111),(152096111668611465,155633230544625685),(3094979016512442,3537118876014220),(-16998104958570491,-16318180760227671),(-9956332876209325,-9687242798473938),(-13598483966856393,-12238635570170754),(-14288649080535875,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]),((256,7336,2,0),[(61310060517579817,66026219018932111),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-6752930747884004),(-16318180760227671,-13598483966856393),(-14144957591112962,-12916323731298583),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]),((256,7336,3,0),[(61310060517579817,66026219018932111),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6768140664833530),(-16318180760227671,-13598483966856393),(-14460611646403628,-12916323731298583),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]),((256,7893,0,0),[(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-19037877553598949,-17501649640675015),(-13454503886769358,-12916323731298583),(-17600657495459069,-16318180760227671),(-15077377813932166,-12916323731298583),(-4927571378594917,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,7893,2,0),[(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,7893,3,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,7893,5,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,7901,0,0),[(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-16318180760227671,-15189307036479100),(-13557998047358212,-12916323731298583),(-14787266734576065,-13598483966856393),(-16368300419760751,-15069044353181680),(-3877935067554214,-2719696793371279),(-3498171010560034,-3229080932824647)]),((256,7901,1,0),[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-13740494712898370,-12916323731298583),(-13598483966856393,-10878787173485114),(-16904545828831607,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((256,7955,0,0),[(60131020892241743,61310060517579817),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-12916323731298583,-8704212924482193),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,7955,1,0),[(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12861175892853536,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,7955,7,0),[(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12620463176514195,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8679877633823704),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,7955,9,0),[(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12506583354896654,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8801307650144539),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L6865S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6865S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6865S5O0.localLedger at h
  simp at h
theorem linksP256L6865S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6865S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6865S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L6865S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6865S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6865S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L6887S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6887S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6887S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L7336S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7336S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7336S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L7336S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7336S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7336S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L7893S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7893S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7893S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L7893S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7893S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7893S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L7893S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7893S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7893S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L7893S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7893S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7893S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L7901S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7901S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7901S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L7901S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7901S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7901S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L7955S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7955S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7955S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L7955S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7955S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7955S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L7955S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7955S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7955S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L7955S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7955S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7955S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0015
