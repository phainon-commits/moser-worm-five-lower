import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0059
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0059
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,26185,12,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-18155096005872620),(-9974515529200885,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10320365319273144),(-5439393586742557,-2719696793371279),(-4015647938399800,-2152720621883098)]),((768,26185,13,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-18370712503360431),(-9904777469115038,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10363325336262616),(-5355496209428257,-2719696793371279),(-2152720621883098,-1806711584528013)]),((768,26185,17,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-18155126270062116),(-9974506161713660,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10320366039849085),(-5096890871913359,-2719696793371279),(-4305441243766195,-2374660893823676)]),((768,26187,0,0),[(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9418152720738551,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8655631694581822),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,26187,1,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12373026045499235,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,26187,2,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9332238811655098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,26187,3,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12257834055094263,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]),((768,26187,5,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12373023883771414,-10763603109415486),(-2719696793371279,0),(-6389871442627667,-4305441243766195)]),((768,26187,6,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9332241693958859),(-2719696793371279,0),(-6410488561433799,-4305441243766195)]),((768,26187,7,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12257834055094263,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,26187,10,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12373027486651116,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,26187,11,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9332236649927277),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,26187,12,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9332236649927277),(-5439393586742557,-2719696793371279),(-2152720621883098,-772669977988999)]),((768,26187,13,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8853022664809620),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,26187,14,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12373023163195474,-10763603109415486),(-2719696793371279,0),(-3889130655939887,-2152720621883098)]),((768,26187,15,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9422163086134730),(-2719696793371279,0),(-3875700561563098,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L26185S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26185S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26185S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L26185S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26185S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26185S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L26185S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26185S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26185S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L26187S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L26187S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L26187S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L26187S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L26187S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L26187S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L26187S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L26187S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L26187S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L26187S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L26187S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L26187S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L26187S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26187S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26187S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0059
