import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0268
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0268
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34870,18,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-6982305922377418,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7790632159624204),(-4893429769963806,-2719696793371279),(-4305441243766195,-3225675490930413)]),((768,34870,19,0),[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8525098642406176,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,34870,20,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8141015092937391,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,34870,21,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-8141015092937391,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2246843692367319)]),((768,34871,0,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7974158528183165,-6458161865649292),(-11728692421413639,-11558711371827934),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,34871,7,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8010898533655284,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,34871,8,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8307352122438604,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4242344011546883,-2152720621883098)]),((768,34871,10,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8010898533655284,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]),((768,34871,11,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8010898533655284,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]),((768,34871,18,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-7618484405739774,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,34871,19,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8390406425902660,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,34871,20,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-8162417639518537,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,34871,21,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8010898533655284,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,34871,22,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-8010898533655284,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2374833111473427)]),((768,34871,25,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-7581970661112935,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,-890145473549033)]),((768,34871,26,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8340745773243601,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,-187442698794921)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34870S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34870S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34870S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34870S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34870S19O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34870S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34870S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34870S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34870S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34870S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34870S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34870S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34871S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34871S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34871S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34871S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34871S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34871S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34871S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S19O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34871S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34871S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34871S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S22O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34871S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L34871S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0268
