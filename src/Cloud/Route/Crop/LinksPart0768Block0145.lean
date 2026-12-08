import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0145
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0145
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27671,37,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-337102718731995)]),((768,27671,38,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-375155613567485)]),((768,27673,1,0),[(71331897332953441,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-15638256561884852,-15298294462713442),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4147374264332715,-2152720621883098)]),((768,27673,2,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8759491907748389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27673,4,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1112312006334891)]),((768,27673,5,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1097517141127024)]),((768,27673,6,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9114220634558003),(-5439393586742557,-4079545190056918),(-2152720621883098,-487233995334078)]),((768,27673,7,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8994737614428072),(-4079545190056918,-2719696793371279),(-2152720621883098,-409467998696465)]),((768,27673,11,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8994737614428072),(-2719696793371279,-1359848396685640),(-3928221900705463,-2152720621883098)]),((768,27673,13,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-16255334288435611,-14958332363542032),(-10763603109415486,-9786659219816185),(-1359848396685640,-62556800264027),(-2871352448375234,-2152720621883098)]),((768,27673,14,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9026718215813985),(-1359848396685640,0),(-3916632877856343,-2152720621883098)]),((768,27673,15,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8994737614428072),(-2719696793371279,-1359848396685640),(-2152720621883098,-451185022188783)]),((768,27673,20,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-451097832499997)]),((768,27673,21,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-515670804245206)]),((768,27673,22,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-269365698032582)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27671S37O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S37O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S37O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27671S38O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S38O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S38O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27673S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27673S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27673S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27673S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27673S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27673S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27673S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S10O0.localLedger at h
  simp at h
theorem linksP768L27673S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27673S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27673S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27673S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27673S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27673S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27673S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S22O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0145
