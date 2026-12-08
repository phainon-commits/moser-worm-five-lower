import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0018
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1857,9,0),[(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-16318180760227671,-13598483966856393),(13359172410433118,15683485222150615),(-2719696793371279,-517876487198707),(4305441243766194,5604985540721417)]),((783,1857,10,0),[(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-13598483966856393,-11311619126472436),(13291597519320290,15584670481718583),(-2719696793371279,-517876487198707),(4305441243766194,5604985540721417)]),((783,1862,0,0),[(3537118876014219,4716158501352293),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(12916323731298582,13185413809033969),(-14958332363542032,-13598483966856393),(15069044353181679,15611739637494871),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]),((783,1862,1,0),[(3537118876014219,4716158501352293),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(12916323731298582,13329370830690913),(-16318180760227671,-14310577647553496),(15069044353181679,15951746997842536),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1870,0,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16998104958570491),(12916323731298582,13185413809033969),(-15882207096140293,-13598483966856393),(13437053699221191,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1870,2,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16084991577281830,-13598483966856393),(12943134920888214,15069044353181679),(-2719696793371279,0),(1604009249043679,4305441243766194)]),((783,1870,4,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1435135792232332,4305441243766194)]),((783,1870,5,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17078436655915816),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1870,6,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(1464720478616484,4305441243766194)]),((783,1870,7,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17078399906542856),(-2719696793371279,0),(0,4305441243766194)]),((783,1870,8,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16085021120895385,-13598483966856393),(12943109700730301,15069044353181679),(-5439393586742557,-2719696793371279),(229421291353597,4305441243766194)]),((783,1870,10,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16084991577281830,-13598483966856393),(12943134920888214,15069044353181679),(-2719696793371279,0),(245689013783599,3455206309826949)]),((783,1870,11,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(54444556327237,4305441243766194)]),((783,1870,12,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17078430891308292),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1870,13,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(68622608530139,3457097821670444)]),((783,1870,14,0),[(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17078399906542856),(-2719696793371279,0),(0,4055131176476943)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1857S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1857S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1857S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1857S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1857S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1857S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1862S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1862S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1862S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1862S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1862S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1862S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1870S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1870S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1870S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1870S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1870S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1870S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1870S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1870S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1870S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1870S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L1870S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L1870S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1870S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1870S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0018
