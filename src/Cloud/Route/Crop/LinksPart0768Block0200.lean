import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0200
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0200
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,29581,9,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8341792409797002,-8207247370929309),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1121662920313193)]),((768,29581,10,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8476337448664696,-8341792409797002),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1194665189408959)]),((768,29581,11,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8476337448664696,-8341792409797002),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1177688420253623)]),((768,29581,12,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8610882487532389,-8476337448664696),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1234474127811152)]),((768,29583,12,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1167337346870074)]),((768,29584,12,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1103193838385332)]),((768,29590,0,0),[(71626657239287959,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1120163401781264)]),((768,29590,3,0),[(71626657239287959,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9956332876209325),(-4079545190056918,-2719696793371279),(-2152720621883098,-1092285759799870)]),((768,29595,1,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1140186045436583)]),((768,29595,3,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3189347654896192,-2152720621883098)]),((768,29595,5,0),[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1120130975863947)]),((768,29602,0,0),[(71331897332953441,71921417145622478),(345753370130390018,345974440060140906),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12578597669342164,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1159577464568130)]),((768,29604,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4759469388399738,-4079545190056918),(-2152720621883098,-1377552407108802)]),((768,29604,4,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1115195751248289)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L29581S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29581S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29581S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L29581S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29581S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29581S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L29581S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29581S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29581S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L29581S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29581S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29581S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L29583S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29583S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29583S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L29584S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29584S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29584S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L29590S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29590S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29590S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L29590S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29590S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29590S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L29595S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29595S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29595S0O0.localLedger at h
  simp at h
theorem linksP768L29595S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29595S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29595S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L29595S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29595S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29595S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L29595S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29595S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29595S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L29602S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29602S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29602S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L29604S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29604S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29604S2O0.localLedger at h
  simp at h
theorem linksP768L29604S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29604S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29604S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L29604S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29604S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29604S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0200
