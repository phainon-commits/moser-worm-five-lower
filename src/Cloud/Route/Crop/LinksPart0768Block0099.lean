import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0099
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0099
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27490,8,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-9306947316723726),(-1359848396685640,0),(-4034181151586355,-2152720621883098)]),((768,27490,9,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8743892879791059),(-2719696793371279,-1359848396685640),(-2152720621883098,-15187579095374)]),((768,27490,10,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8668670516222985),(-1359848396685640,0),(-2152720621883098,0)]),((768,27490,14,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-807382282764890)]),((768,27490,15,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-208473428190831)]),((768,27490,18,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9046312116784779),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,27490,22,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-752461425741062)]),((768,27490,23,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-129107032389636)]),((768,27490,26,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9727058222059593),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27490,27,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8939041417692396),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27490,28,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9346545846951329),(-5439393586742557,-2719696793371279),(-4305441243766195,-2908288450503134)]),((768,27490,29,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9726881680954201),(-5439393586742557,-2719696793371279),(-2152720621883098,-1132006787937338)]),((768,27490,30,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8668670516222985),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27490,31,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8668670516222985),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,27490,32,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8936027248533790),(-2719696793371279,-1359848396685640),(-4305441243766195,-2416764146020037)]),((768,27490,33,0),[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-15545845850050947,-13598483966856393),(-10763603109415486,-9912465293822944),(-2719696793371279,-1359848396685640),(-2152720621883098,-1270342236395412)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27490S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27490S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27490S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27490S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27490S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27490S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27490S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S22O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27490S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27490S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27490S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S27O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27490S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S28O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27490S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S29O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27490S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S30O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27490S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S31O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27490S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S32O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27490S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27490S33O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27490S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0099
