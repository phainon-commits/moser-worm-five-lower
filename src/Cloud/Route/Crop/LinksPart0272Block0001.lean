import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0272Block0001
import Cloud.Route.Crop.Target0272
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0272Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((272,322,1,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-12916323731298583,-8673406141303158),(0,2719696793371278),(-3851727000026680,0)]),((272,322,2,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-10225422953944712,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-9015848327753364),(0,2719696793371278),(-3954061033351524,0)]),((272,322,3,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-10225422953944712),(-16318180760227671,-10878787173485114),(-12916323731298583,-9358252323678730),(0,2719696793371278),(-4058375929936470,0)]),((272,333,2,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-10225422953944712,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8761848191073430),(0,2719696793371278),(-4305441243766195,0)]),((272,333,3,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-10763603109415486,-10225422953944712),(-10878787173485114,-5439393586742557),(-12916323731298583,-9121332719089546),(0,2719696793371278),(-4305441243766195,0)]),((272,333,5,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17040516347053356,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]),((272,333,7,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-9533788946210766,-5439393586742557),(-10763603109415486,-8610882487532389),(-5439393586742557,-907118639824667),(-15652861465260436,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]),((272,333,8,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17040160382538809,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]),((272,356,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-6458161865649292,-5919981710178518),(-10878787173485114,-5439393586742557),(-11489287212636114,-8610882487532389),(0,2719696793371278),(-4125272038513462,0)]),((272,364,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-6458161865649292,-5919981710178518),(-10878787173485114,-5439393586742557),(-12490214031259058,-8610882487532389),(0,2719696793371278),(-3695064423100999,0)]),((272,364,1,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-11836848370566775,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]),((272,364,2,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-11815736216089602,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]),((272,364,4,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12895315339756825,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]),((272,364,6,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12895956652343763,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]),((272,642,1,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-16429952897219602,-12916323731298583),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((272,642,2,0),[(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-16429952897219602,-12916323731298583),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0272.rows batchQueries = true := by native_decide
theorem linksP272L322S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L322S1O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L322S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP272L322S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L322S2O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L322S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP272L322S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L322S3O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L322S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP272L333S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L333S2O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L333S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP272L333S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L333S3O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L333S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP272L333S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L333S5O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L333S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP272L333S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L333S7O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L333S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP272L333S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L333S8O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L333S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP272L356S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L356S0O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L356S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP272L364S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L364S0O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L364S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP272L364S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L364S1O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L364S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP272L364S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L364S2O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L364S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP272L364S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L364S4O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L364S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP272L364S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L364S6O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L364S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP272L642S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L642S1O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L642S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP272L642S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L642S2O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L642S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0272Block0001
