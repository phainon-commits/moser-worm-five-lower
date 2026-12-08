import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0778Block0001
import Cloud.Route.Crop.Target0778
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0778Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((778,419,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(2152720621883097,2690900777353871),(-21757574346970227,-16318180760227671),(-3215101039005348,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((778,471,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(-3650176865471012,0),(-5439393586742557,-2719696793371279),(0,4099264291097352)]),((778,471,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4061720122875771,0),(-5439393586742557,-2719696793371279),(0,4080684961050613)]),((778,471,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(538180155470774,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4062120763098622)]),((778,471,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(0,538180155470774),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4043570256089497)]),((778,471,4,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(-3707648561323783,0),(-5439393586742557,-2719696793371279),(0,4252404692826459)]),((778,471,5,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4114322166523458,0),(-5439393586742557,-2719696793371279),(0,4177380487641989)]),((778,471,6,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4104278058490511)]),((778,471,7,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(0,538180155470774),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4031175629339033)]),((778,471,10,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8369586825257281,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((778,477,0,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(2690900777353871,3229080932824645),(-21757574346970227,-16318180760227671),(-3534502809761927,0),(-5439393586742557,-2719696793371279),(0,4153008447610541)]),((778,477,1,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(2152720621883097,2690900777353871),(-21757574346970227,-16318180760227671),(-3955409951511914,0),(-5439393586742557,-2719696793371279),(0,4143738958713502)]),((778,477,2,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,3767261088295419),(-21757574346970227,-16318180760227671),(-3328078699545534,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((778,477,3,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(2690900777353871,3229080932824645),(-21757574346970227,-16318180760227671),(-3751002012776702,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((778,477,4,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(2152720621883097,2690900777353871),(-21757574346970227,-16318180760227671),(-4146850405624059,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((778,477,5,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4078155018923941,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0778.rows batchQueries = true := by native_decide
theorem linksP778L419S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L419S0O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L419S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP778L471S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L471S0O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L471S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP778L471S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L471S1O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L471S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP778L471S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L471S2O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L471S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP778L471S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L471S3O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L471S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP778L471S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L471S4O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L471S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP778L471S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L471S5O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L471S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP778L471S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L471S6O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L471S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP778L471S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L471S7O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L471S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP778L471S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L471S10O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L471S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP778L477S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L477S0O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L477S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP778L477S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L477S1O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L477S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP778L477S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L477S2O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L477S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP778L477S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L477S3O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L477S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP778L477S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L477S4O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L477S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP778L477S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L477S5O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L477S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0778Block0001
