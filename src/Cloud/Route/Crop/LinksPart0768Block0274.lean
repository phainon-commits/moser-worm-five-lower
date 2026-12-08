import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0274
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0274
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34885,23,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8170647337333609,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,34885,24,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8201185345686882,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,34885,25,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8167698020009636,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]),((768,34889,0,0),[(70742377520284405,71331897332953441),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8442656107915502,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8341792409797002),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,34889,1,0),[(70742377520284405,71331897332953441),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8355953528465306,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8341792409797002),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((768,34889,7,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-7572151372773387,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7617929562265681),(-2719696793371279,-360932885656279),(-3502427812927824,-2152720621883098)]),((768,34889,8,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8212757074713433,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,34889,9,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8590284103700707,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,34889,11,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8212757074713433,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]),((768,34889,12,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8212757074713433,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]),((768,34889,19,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-7774451626882989,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,34889,20,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-7177651898086420,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7790921831152237),(-5439393586742557,-2719696793371279),(-4305441243766195,-3002051233017167)]),((768,34889,21,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8512678795497799,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,34889,22,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-8264472809954454,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,34889,23,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-7902716305998321,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,-571795743665408)]),((768,34889,25,0),[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8212757074713433,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34885S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34885S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34885S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34885S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34885S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34885S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34885S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34885S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34885S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34889S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34889S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34889S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34889S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34889S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34889S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34889S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34889S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S19O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34889S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34889S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34889S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S22O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34889S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L34889S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34889S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34889S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0274
