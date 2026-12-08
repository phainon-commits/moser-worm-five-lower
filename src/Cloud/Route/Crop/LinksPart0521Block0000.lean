import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0521Block0000
import Cloud.Route.Crop.Target0521
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0521Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((521,232,0,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-21757574346970227,-16318180760227671),(-4293370155612961,0),(-5439393586742557,-2719696793371279),(-3487434789336352,0)]),((521,232,1,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,538180155470774),(-21475911299939132,-16318180760227671),(-4305441243766195,-597699728146102),(-5439393586742557,-2719696793371279),(-3430932988699332,0)]),((521,232,9,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4239187888928022,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((521,250,1,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4136093647986078,0)]),((521,258,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-10878787173485114,-5439393586742557),(-2623198344299596,0),(-5439393586742557,-2719696793371279),(-3748057739484313,0)]),((521,258,1,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,538180155470774),(-10878787173485114,-5439393586742557),(-3000922811094534,0),(-5439393586742557,-2719696793371279),(-3897783331831962,0)]),((521,286,0,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-10878787173485114,-9518938776799475),(0,538180155470774),(-16318180760227671,-13598483966856393),(-4189891847694795,-1402527569202348),(-5439393586742557,0),(-3398888976630666,0)]),((521,295,0,0),[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(0,538180155470774),(-16318180760227671,-10878787173485114),(-4305441243766195,-1397778973755249),(-5439393586742557,0),(-4305441243766195,0)]),((521,295,1,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(0,538180155470774),(-16318180760227671,-10959185434032931),(-4135982679291259,-1171982179381759),(-5439393586742557,0),(-4305441243766195,0)]),((521,295,2,0),[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-9518938776799475,-8839014578456656),(0,538180155470774),(-16318180760227671,-10878787173485114),(-4305441243766195,-1397773209147726),(-5439393586742557,0),(-3704968018825572,0)]),((521,295,3,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-9518938776799475,-8839014578456656),(0,538180155470774),(-16318180760227671,-10959167419634421),(-4135987723322842,-1171976414774236),(-5439393586742557,0),(-3381474097303579,0)]),((521,299,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(538180155470774,1076360310941548),(-10878787173485114,-8159090380113836),(-2141816866753278,0),(-5439393586742557,0),(-4305441243766195,0)]),((521,299,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(0,538180155470774),(-10878787173485114,-8159090380113836),(-2550740830614758,0),(-5439393586742557,0),(-4305441243766195,0)]),((521,299,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-3453099345777280,0),(-5439393586742557,0),(-4305441243766195,0)]),((521,301,0,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(0,538180155470774),(-10878787173485114,-5439393586742557),(-3220986703286366,0),(-5439393586742557,0),(-4305441243766195,0)]),((521,301,1,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(0,538180155470774),(-10878787173485114,-5955244534972857),(-2685545456964973,0),(-5439393586742557,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0521.rows batchQueries = true := by native_decide
theorem linksP521L232S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L232S0O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L232S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP521L232S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L232S1O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L232S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP521L232S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L232S9O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L232S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP521L250S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L250S1O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L250S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP521L258S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L258S0O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L258S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP521L258S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L258S1O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L258S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP521L286S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L286S0O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L286S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP521L295S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L295S0O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L295S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP521L295S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L295S1O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L295S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP521L295S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L295S2O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L295S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP521L295S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L295S3O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L295S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP521L299S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L299S0O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L299S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP521L299S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L299S1O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L299S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP521L299S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L299S2O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L299S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP521L301S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L301S0O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L301S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP521L301S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L301S1O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L301S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0521Block0000
