import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0012
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,7471,4,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-14316039613181572,-13992684042240132),(-19037877553598949,-16318180760227671),(-16481385446116054,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7471,5,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-15069044353181680,-13992684042240132),(-16318180760227671,-13598483966856393),(-16342109646055785,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7471,6,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-14316039613181572,-13992684042240132),(-16318180760227671,-13598483966856393),(-17068105038082657,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7471,7,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-15069044353181680,-13992684042240132),(-13598483966856393,-10878787173485114),(-14805668082365530,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7471,8,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-14316039613181572,-13992684042240132),(-13598483966856393,-10878787173485114),(-15711999132687363,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7471,9,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-15069044353181680,-13992684042240132),(-16318180760227671,-13598483966856393),(-16377603775726988,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7471,10,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-14316039613181572,-13992684042240132),(-16318180760227671,-13598483966856393),(-16276762775750610,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7472,0,0),[(61310060517579817,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13185413809033971,-12916323731298583),(-21757574346970227,-19037877553598949),(-16389354928162693,-15069044353181680),(-4759469388399738,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7472,1,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13853715207530465,-12916323731298583),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7472,2,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13853715207530465,-12916323731298583),(-19037877553598949,-16318180760227671),(-16604603931920911,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7472,3,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13853715207530465,-12916323731298583),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7472,4,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13629393432106931,-12916323731298583),(-21757574346970227,-19037877553598949),(-15787263289659979,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7472,5,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13499605455453637,-12916323731298583),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7472,6,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13853715207530465,-12916323731298583),(-19037877553598949,-16318180760227671),(-15815841331455421,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7472,7,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13504146525029907,-12916323731298583),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7473,0,0),[(61310060517579817,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-13454503886769358,-12916323731298583),(-19037877553598949,-16318180760227671),(-16168120100067745,-15069044353181680),(-4759469388399738,-4079545190056918),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L7471S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7471S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7471S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L7471S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7471S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7471S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L7471S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7471S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7471S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L7471S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7471S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7471S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L7471S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7471S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7471S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L7471S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7471S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7471S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L7471S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7471S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7471S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L7472S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7472S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7472S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L7472S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7472S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7472S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L7472S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7472S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7472S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L7472S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7472S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7472S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L7472S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7472S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7472S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L7472S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7472S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7472S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L7472S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7472S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7472S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L7472S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7472S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7472S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP0L7473S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7473S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7473S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0012
