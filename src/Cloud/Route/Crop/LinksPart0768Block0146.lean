import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0146
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0146
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27673,23,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-336137867547828)]),((768,27673,30,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-557721454397919)]),((768,27673,31,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-378187797124601)]),((768,27674,1,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-2152720621883098,-981203213982882)]),((768,27674,2,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-879046442339371)]),((768,27674,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3748008019744426,-2152720621883098)]),((768,27674,4,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-915037048833495)]),((768,27674,5,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4189227476677765,-2608253599296129)]),((768,27676,2,0),[(72805696864626033,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1109673977817163)]),((768,27676,3,0),[(72510936958291515,72805696864626033),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1111972615066973)]),((768,27677,1,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8741055251737845),(-5439393586742557,-4079545190056918),(-2152720621883098,-1278484023945757)]),((768,27677,2,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1207569263349271)]),((768,27677,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-8775558589491027,-8610882487532389),(-15552548647448355,-14958332363542032),(-9687242798473938,-9443252902757751),(-4847116913123749,-4079545190056918),(-2152720621883098,-860828120838761)]),((768,27677,4,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9057045815992670,-8610882487532389),(-16125000115219509,-14958332363542032),(-9687242798473938,-9168100259347983),(-4079545190056918,-2719696793371279),(-2152720621883098,-631349903985874)]),((768,27677,7,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3796887568084114,-2152720621883098)]),((768,27677,8,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9057045815992670,-8610882487532389),(-16125000115219509,-14958332363542032),(-9687242798473938,-9168100259347983),(-2719696793371279,-1359848396685640),(-2152720621883098,-686436493475989)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27673S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27673S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S30O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27673S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27673S31O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27673S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27674S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27674S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27674S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27674S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27674S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27674S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27674S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27674S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27674S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27674S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27674S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27674S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27674S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27674S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27674S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27676S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27676S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27676S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27676S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27676S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27676S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27677S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27677S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27677S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27677S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27677S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27677S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27677S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27677S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27677S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27677S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27677S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27677S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27677S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27677S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27677S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27677S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27677S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27677S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0146
