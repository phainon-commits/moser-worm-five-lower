import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0267
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0267
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34866,6,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8411061735233632,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((768,34866,10,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-4234644657623930,-2152720621883098)]),((768,34866,12,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8442999822639063,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,34866,13,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8424789427473798,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,34866,14,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8447426320640813,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]),((768,34869,2,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7494060396386663,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]),((768,34869,3,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7494060396386663,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]),((768,34869,4,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7738811940871829,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]),((768,34869,5,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7738811940871829,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]),((768,34869,8,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-7657244185572776,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,-366973473764478)]),((768,34869,10,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-7617490010942051,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,-498649359381567)]),((768,34870,0,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-8104275087465273,-6458161865649292),(-11728692421413639,-11558711371827934),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,34870,7,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8141015092937391,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,34870,9,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8141015092937391,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]),((768,34870,10,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8141015092937391,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]),((768,34870,17,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-7732835484022324,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34866S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34866S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34866S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34866S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34866S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34866S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34866S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34866S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34866S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34866S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34866S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34866S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34866S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34866S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34866S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34869S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34869S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34869S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34869S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34869S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34869S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34869S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34869S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34869S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34869S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34869S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34869S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34869S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34869S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34869S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34869S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34869S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34869S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34870S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34870S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34870S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34870S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34870S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34870S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34870S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34870S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34870S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34870S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34870S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34870S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L34870S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34870S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34870S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0267
