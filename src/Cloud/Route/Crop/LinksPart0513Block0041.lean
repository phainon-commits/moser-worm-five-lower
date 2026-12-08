import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0041
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0041
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,8811,0,0),[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(5305678314021330,5747818173523107),(-6119317785085377,-5439393586742557),(-4059422206201901,-3229080932824647),(-8159090380113836,-7479166181771017),(-4305441243766195,-3767261088295421),(-2719696793371279,-2039772595028460),(-1345450388676937,-1076360310941549)]),((513,8951,0,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-3958576882769881,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]),((513,8976,1,0),[(61899580330248853,62489100142917890),(328952055469322472,330720614907329582),(5305678314021330,5747818173523107),(-1359848396685640,-679924198342820),(-4012609269659221,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549)]),((513,8991,1,0),[(63078619955586927,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-679924198342820,0),(-4280579932671229,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2379734694199870,-2039772595028460),(-1614540466412324,-1076360310941549)]),((513,9325,1,0),[(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(-2039772595028460,-1359848396685640),(-3732324684402071,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]),((513,9338,5,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-679924198342820,0),(-3913388844972756,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]),((513,9338,6,0),[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-4240710465890043,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]),((513,9339,3,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-679924198342820,0),(-4153850080308904,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,9339,4,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-679924198342820,0),(-4153850080308904,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,9429,2,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2337309839954116),(-1359848396685640,-679924198342820),(-538180155470775,0)]),((513,9432,0,0),[(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,5747818173523107),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3430845799010545),(-1359848396685640,-679924198342820),(-538180155470775,-403635116603082)]),((513,9434,1,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2337309119378176),(-1359848396685640,-679924198342820),(-538180155470775,0)]),((513,9496,0,0),[(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-679924198342820,0),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-6348258902646704,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]),((513,9496,1,0),[(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-679924198342820,0),(-3229080932824647,-2959990855089260),(-5439393586742557,-4079545190056918),(-6192620264132302,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]),((513,9499,1,0),[(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-707954332207595),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((513,9499,2,0),[(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-707954332207595),(-1359848396685640,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L8811S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8811S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8811S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L8951S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8951S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8951S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L8976S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8976S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8976S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L8991S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8991S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8991S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L9325S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9325S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9325S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L9338S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9338S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9338S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L9338S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9338S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9338S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L9339S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9339S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9339S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L9339S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9339S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9339S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L9429S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9429S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9429S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L9432S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9432S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9432S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L9434S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9434S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9434S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L9496S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9496S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9496S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L9496S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9496S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9496S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L9499S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9499S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9499S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L9499S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L9499S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L9499S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0041
