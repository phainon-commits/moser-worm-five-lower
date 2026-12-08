import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0004
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,5075,0,0),[(62489100142917890,63668139768255964),(148558992792597245,152096111668611465),(3537118876014220,7074237752028440),(-22097536446141637,-21757574346970227),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-12676515337764418,-10763603109415486),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]),((256,5454,1,0),[(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655809904044852,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((256,5454,2,0),[(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655818550956136,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-8968005688191882),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((256,5454,3,0),[(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655809904044852,-12916323731298583),(-16318180760227671,-10878787173485114),(-17107413176206287,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((256,5454,4,0),[(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655809904044852,-12916323731298583),(-10878787173485114,-5439393586742557),(-16530152584609043,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((256,5465,0,0),[(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16934479994546843,-12916323731298583),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195)]),((256,5465,2,0),[(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12151625484938000,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8917525740688611),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((256,5465,4,0),[(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10050686891282437),(-13598483966856393,-10878787173485114),(-15823236602331534,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((256,5465,7,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10876849544781434,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-9650194386499336),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((256,5465,8,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10750450436775743,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-9768241298780090),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((256,5465,9,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-17202359144414423,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((256,5465,11,0),[(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12672615580775086,-8610882487532389),(-19037877553598949,-16318180760227671),(-14939815543458120,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((256,5465,12,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-13598483966856393),(-16853712078541610,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((256,5465,13,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-16505064292092858,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L5026S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5026S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5026S4O0.localLedger at h
  simp at h
theorem linksP256L5075S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5075S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5075S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L5454S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5454S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5454S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L5454S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5454S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5454S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L5454S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5454S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5454S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L5454S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5454S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5454S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L5465S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5465S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5465S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L5465S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5465S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5465S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L5465S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5465S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5465S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L5465S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5465S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5465S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L5465S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5465S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5465S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L5465S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5465S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5465S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L5465S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5465S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5465S10O0.localLedger at h
  simp at h
theorem linksP256L5465S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5465S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5465S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L5465S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5465S12O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5465S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L5465S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5465S13O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5465S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0004
