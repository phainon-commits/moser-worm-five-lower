import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0002
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,612,1,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-11561702932916410,-10763603109415486),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(111554523057937,2719696793371278),(-4305441243766195,-3453646983491967)]),((848,622,2,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2415745972216282)]),((848,664,2,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2600527584063382)]),((848,687,0,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-9687242798473938,-8610882487532389),(-3059658892542689,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-561917368098748)]),((848,687,3,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-9254356802291)]),((848,695,4,0),[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(-9990815677548205,-8658623525886277),(-4079545190056918,-2719696793371279),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-3110876214412947)]),((848,722,4,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2242703263013899)]),((848,730,4,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2220739387775199)]),((848,759,9,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2546571578223722)]),((848,762,5,0),[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(2719696793371278,4079545190056917),(-4079524833786602,-2152720621883098)]),((848,762,11,0),[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2261835995382850)]),((848,766,1,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(0,679924198342819),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2194556540405577)]),((848,778,1,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2181112034509981)]),((848,783,2,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(1359848396685639,2039772595028458),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2207279749784854)]),((848,789,3,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(2039772595028458,2719696793371278),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2942876816217280)]),((848,794,1,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-9687242798473938,-9149062643003164),(-2039772595028460,-1359848396685640),(-11301783264886261,-10763603109415486),(1359848396685639,2613603155077506),(-3229080932824647,-2308084000388273)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L612S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L612S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L612S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L622S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L622S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L622S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L664S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L664S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L664S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L687S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L687S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L687S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L687S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L687S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L687S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L695S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L695S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L695S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L722S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L722S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L722S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L730S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L730S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L730S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L759S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L759S9O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L759S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L762S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L762S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L762S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L762S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L762S11O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L762S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L766S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L766S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L766S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L778S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L778S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L778S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L783S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L783S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L783S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L789S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L789S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L789S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP848L794S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L794S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L794S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0002
