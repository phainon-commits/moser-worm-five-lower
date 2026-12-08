import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0269
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0269
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34871,27,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4413660220796115),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]),((768,34872,3,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-7296365343112025,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6483794193000462),(-2719696793371279,0),(-2152720621883098,0)]),((768,34872,4,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-7296365343112025,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6483794193000462),(-2719696793371279,0),(-2152720621883098,0)]),((768,34872,5,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-7542211442450628,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]),((768,34872,6,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-7542211442450628,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]),((768,34872,9,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-7412973985815783,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,-603717978400150)]),((768,34872,11,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-7420888791944909,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,-689166755714086)]),((768,34874,0,0),[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-11218749272656524,-10878787173485114),(-8610882487532389,-6735074155505465),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,34874,1,0),[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-11558711371827934,-11218749272656524),(-8610882487532389,-6908762500750427),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,34874,15,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8363698278672502,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6760553000181336),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,34874,28,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8019715500861765,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6579114860697595),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,34874,29,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8577027668125549,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,34874,30,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-7465191962487248,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7267307397740289),(-5439393586742557,-4079545190056918),(-4305441243766195,-2467178521112733)]),((768,34874,31,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8178472071470187,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,34874,36,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8476997316082098,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((768,34874,47,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8587549518006967,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34871S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34871S27O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34871S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34872S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34872S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34872S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34872S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34872S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34872S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34872S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34872S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34872S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34872S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34872S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34872S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34872S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34872S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34872S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34872S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34872S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34872S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34874S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34874S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34874S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34874S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34874S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34874S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34874S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34874S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34874S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34874S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34874S28O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34874S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34874S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34874S29O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34874S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34874S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34874S30O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34874S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34874S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34874S31O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34874S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34874S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34874S36O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34874S36O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L34874S47O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34874S47O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34874S47O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0269
