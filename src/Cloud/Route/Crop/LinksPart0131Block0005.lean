import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0005
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,2193,1,0),[(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-20397725950284588),(-7586590994042647,-6458161865649292),(-16318180760227671,-13598483966856393),(-10110890290525187,-8610882487532389),(-6799241983428197,-5439393586742557),(0,1263451368677566)]),((131,2195,0,0),[(60131020892241743,61310060517579817),(10611356628042660,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-20397725950284588),(-7417792477129099,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6754369017461001),(-6119317785085377,-5439393586742557),(0,1248944733845850)]),((131,2195,1,0),[(58951981266903670,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-20397725950284588),(-7633721704575035,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6658844426772741),(-6799241983428197,-5439393586742557),(0,1802378040822573)]),((131,2199,0,0),[(60720540704910780,61310060517579817),(24759832132099540,28296951008113761),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-17678029156913310),(-10131683950436712,-9220308147956283),(-5609374636328262,-5439393586742557),(0,583588689505656)]),((131,2214,0,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-10254761203357254,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((131,2214,1,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-21757574346970227,-19037877553598949),(-9689442716819915,-8610882487532389),(-8085635949615482,-5439393586742557),(0,2152720621883097)]),((131,2214,2,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-21757574346970227,-19037877553598949),(-10196409684281280,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1951156796384563)]),((131,2214,3,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-10187293678059542,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((131,2214,4,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4707926141024444),(-16318180760227671,-13598483966856393),(-10477016366983779,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((131,2220,0,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19335372014328146),(-4843621399236970,-4305441243766195),(-21571431567171750,-19037877553598949),(-8156322287638868,-5760936188618002),(-7838379683161557,-5439393586742557),(0,2152720621883097)]),((131,2220,1,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19300233128595550),(-5381801554707744,-4843621399236970),(-21543084830253169,-19037877553598949),(-8532702159729058,-6108748106975915),(-7859790876653987,-5439393586742557),(0,2152720621883097)]),((131,2220,2,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19352727806428121),(-5919981710178518,-5381801554707744),(-21472008660646038,-19037877553598949),(-8610882487532389,-6476976824028534),(-7855300247393544,-5439393586742557),(0,2152720621883097)]),((131,2220,3,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19427479633907127),(-6458161865649292,-5919981710178518),(-21399207432237638,-19037877553598949),(-8610882487532389,-6844862546933533),(-7776627045646994,-5439393586742557),(0,1767182229590687)]),((131,2220,5,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4718465284728431),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((131,2220,6,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4851349576197536),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((131,2220,9,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4966566786760421),(-8159090380113836,-5439393586742557),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L2193S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2193S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2193S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L2195S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2195S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2195S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L2195S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2195S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2195S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L2199S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2199S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2199S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L2214S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2214S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2214S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L2214S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2214S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2214S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L2214S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2214S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2214S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP131L2214S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2214S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2214S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP131L2214S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2214S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2214S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP131L2220S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2220S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2220S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP131L2220S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2220S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2220S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP131L2220S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2220S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2220S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP131L2220S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2220S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2220S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP131L2220S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2220S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2220S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP131L2220S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2220S6O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2220S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP131L2220S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2220S9O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2220S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0005
