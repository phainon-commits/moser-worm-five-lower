import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0005
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,3373,3,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2708729987846675),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3373,4,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-236348908444403),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3450,3,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8839014578456656,-8159090380113836),(-1961920039206009,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-4079545190056918,-3399620991714099),(-538180155470775,0)]),((513,3458,1,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-8839014578456656,-8159090380113836),(-1471165309827237,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1356333607392454),(-4079545190056918,-3399620991714099),(-538180155470775,0)]),((513,3459,2,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-8839014578456656,-8159090380113836),(-1326084549991273,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1532368147899290),(-4079545190056918,-3399620991714099),(-538180155470775,0)]),((513,3473,0,0),[(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-3884841787942750,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3473,1,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-3750099131123407,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3560,0,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2326561729227419),(-4759469388399738,-4079545190056918),(-1076360310941549,0)]),((513,3572,1,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-13598483966856393,-12238635570170754),(-4305441243766195,-2589713900926111),(-4419507289228328,-4079545190056918),(-1076360310941549,0)]),((513,3599,1,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4224818163524978,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((513,3715,0,0),[(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-8839014578456656,-8159090380113836),(-4139188521650007,-3229080932824647),(-10198862975142295,-9518938776799475),(-4305441243766195,-3390543986665132),(-3399620991714099,-2719696793371279),(-538180155470775,0)]),((513,3864,0,0),[(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-1076360310941549,-807270233206162),(-10878787173485114,-9518938776799475),(-2152720621883098,-1336620090815557),(-4079545190056918,-2719696793371279),(-732473369730882,0)]),((513,3864,1,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-680550829194971),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3864,2,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-948909882638844),(-5439393586742557,-2719696793371279),(-2136370753795892,0)]),((513,3864,3,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-975089847704704),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3865,0,0),[(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-538180155470775,-269090077735388),(-10878787173485114,-9518938776799475),(-2152720621883098,-262751531475840),(-5439393586742557,-2719696793371279),(-1955955111571549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L3373S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3373S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3373S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L3373S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3373S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3373S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L3450S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3450S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3450S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L3458S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3458S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3458S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L3459S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3459S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3459S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L3473S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3473S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3473S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L3473S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3473S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3473S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L3560S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3560S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3560S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L3572S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3572S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3572S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L3599S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3599S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3599S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L3715S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3715S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3715S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L3864S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3864S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3864S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L3864S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3864S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3864S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L3864S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3864S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3864S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L3864S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3864S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3864S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L3865S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3865S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3865S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0005
