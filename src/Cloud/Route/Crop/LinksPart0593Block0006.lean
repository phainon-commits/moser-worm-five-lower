import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0593Block0006
import Cloud.Route.Crop.Target0593
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0593Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((593,2012,1,0),[(64847179393594037,65436699206263074),(336026293221350912,339563412097365133),(0,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-3448334897659491),(0,2719696793371278),(-2152720621883098,0)]),((593,2012,2,0),[(64847179393594037,65436699206263074),(336026293221350912,339563412097365133),(0,7074237752028440),(0,339962099171409),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-3386378337153800),(0,2719696793371278),(-2152720621883098,0)]),((593,2012,3,0),[(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2540662134936672),(0,2719696793371278),(-2152720621883098,0)]),((593,2012,4,0),[(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2757971985884374),(0,2719696793371278),(-2152720621883098,0)]),((593,2012,5,0),[(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2540662134936672),(0,2719696793371278),(-2152720621883098,0)]),((593,2013,0,0),[(64257659580925000,64847179393594037),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-3149819020534805),(0,2719696793371278),(-2152720621883098,0)]),((593,2013,1,0),[(63668139768255964,64257659580925000),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-2983662855594628),(0,2719696793371278),(-2152720621883098,0)]),((593,2013,2,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2201990722382470),(0,2719696793371278),(-4235829284469914,0)]),((593,2013,3,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2488967296397922),(2719696793371278,5439393586742556),(-2596949924519400,0)]),((593,2013,4,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2401223484713878),(0,2719696793371278),(-4305441243766195,0)]),((593,2013,5,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2401199705707845),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((593,2013,6,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2201990722382470),(0,2719696793371278),(-4305441243766195,0)]),((593,2013,7,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2201966943376438),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((593,2038,0,0),[(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,5747818173523107),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-2039772595028460),(-5381801554707744,-4329259881475431),(0,339962099171409),(-1345450388676937,-1076360310941549)]),((593,2080,0,0),[(61899580330248853,62489100142917890),(327183496031315362,328952055469322472),(5305678314021330,5747818173523107),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4665226972525389),(0,679924198342819),(-1076360310941549,0)]),((593,2114,1,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-7493791621560902,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0593.rows batchQueries = true := by native_decide
theorem linksP593L2012S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2012S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2012S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP593L2012S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2012S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2012S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP593L2012S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2012S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2012S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP593L2012S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2012S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2012S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP593L2012S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2012S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2012S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP593L2013S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2013S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2013S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP593L2013S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2013S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2013S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP593L2013S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2013S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2013S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP593L2013S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2013S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2013S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP593L2013S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2013S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2013S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP593L2013S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2013S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2013S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP593L2013S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2013S6O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2013S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP593L2013S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2013S7O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2013S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP593L2038S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2038S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2038S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP593L2080S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2080S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2080S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP593L2114S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2114S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2114S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0593Block0006
