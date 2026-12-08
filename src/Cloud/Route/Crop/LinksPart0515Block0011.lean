import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0011
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1691,13,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4038648001840766,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3792015754151209),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1691,14,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3093155810887140),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,1691,15,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2851468155300466),(-1359848396685640,0),(0,1076360310941548)]),((515,1691,16,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3202353330044097),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,1691,17,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2963014031447119),(-1359848396685640,0),(0,1076360310941548)]),((515,1692,2,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3674442980839224),(-5439393586742557,-4079545190056918),(0,1076360310941548)]),((515,1692,3,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3453876126641007),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1692,4,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-5863943960447102,-5439393586742557),(-3426931630502406,-3229080932824647),(-6799241983428197,-6312892314916947),(-4305441243766195,-4132856820861893),(-5226227047452036,-4079545190056918),(0,928077311626539)]),((515,1692,5,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3560849227870013),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1692,6,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3224567245134109),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,1692,7,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2985687673987094),(-1359848396685640,0),(0,1076360310941548)]),((515,1692,8,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3333765484867006),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,1692,9,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3097233550133746),(-1359848396685640,0),(0,1076360310941548)]),((515,1700,1,0),[(61310060517579817,66026219018932111),(332489174345336692,334257733783343802),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3312739799502679),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1700,2,0),[(61310060517579817,66026219018932111),(332489174345336692,334257733783343802),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2185756146445725),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1757,0,0),[(63668139768255964,64257659580925000),(334257733783343802,336026293221350912),(0,1768559438007110),(-10198862975142295,-9518938776799475),(-2152720621883098,-1883630544147711),(-10878787173485114,-9518938776799475),(-3229080932824647,-2164138147658406),(-4079545190056918,-2719696793371279),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1691S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1691S13O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1691S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1691S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1691S14O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1691S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1691S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1691S15O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1691S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1691S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1691S16O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1691S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1691S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1691S17O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1691S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1692S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1692S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1692S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1692S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1692S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1692S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1692S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1692S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1692S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1692S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1692S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1692S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1692S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1692S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1692S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1692S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1692S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1692S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1692S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1692S8O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1692S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L1692S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1692S9O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1692S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L1700S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1700S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1700S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L1700S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1700S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1700S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L1757S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1757S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1757S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0011
