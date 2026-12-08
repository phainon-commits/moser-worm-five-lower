import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0034
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0034
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,11454,3,0),[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-16068333302692142,-15069044353181680),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,11486,0,0),[(64847179393594037,66026219018932111),(155633230544625685,156517510263629240),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-17678029156913310,-16318180760227671),(-16691967279508435,-15069044353181680),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,11486,2,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-16915479848150922,-15069044353181680),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,11486,4,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(-11839963420357035,-11022199800019099),(-13598483966856393,-11770778762593398),(-16093544093118192,-15069044353181680),(-2719696793371279,-1359848396685640),(-3229080932824647,-2186713071294549)]),((256,11566,0,0),[(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,7958517471031995),(-14958332363542032,-13598483966856393),(-12916323731298583,-10964321699335954),(-12238635570170754,-10878787173485114),(-17055411372316936,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((256,11575,0,0),[(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,7958517471031995),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-9518938776799475),(-16604750208836808,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((256,11575,2,0),[(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-11796303724129453),(-9518938776799475,-8159090380113836),(-16472365997070327,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((256,11615,1,0),[(64257659580925000,64847179393594037),(159170349420639905,160938908858647015),(8842797190035550,9727076909039105),(-14278408165199213,-13598483966856393),(-12916323731298583,-11872057872741527),(-10878787173485114,-10198862975142295),(-16094406622518826,-15069044353181680),(-1359848396685640,-1019886297514230),(-3229080932824647,-2690900777353873)]),((256,11633,0,0),[(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,7958517471031995),(-13598483966856393,-12238635570170754),(-12916323731298583,-11365490824927072),(-12238635570170754,-10878787173485114),(-16855914158615409,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((256,11652,0,0),[(62489100142917890,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,7958517471031995),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-16780910129557271,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((256,11652,1,0),[(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,7958517471031995),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-16964742742890892,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((256,11676,1,0),[(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,7958517471031995),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-16964742742890892,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((256,11676,3,0),[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-11582142069465268),(-8159090380113836,-5484682505171334),(-16723954366077812,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((256,11739,0,0),[(64847179393594037,66026219018932111),(152096111668611465,155633230544625685),(7074237752028440,7958517471031995),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-14792539909307760,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,11739,1,0),[(64847179393594037,66026219018932111),(148558992792597245,152096111668611465),(7074237752028440,7958517471031995),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-14729518337562189,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L11454S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11454S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11454S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L11486S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11486S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11486S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L11486S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11486S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11486S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L11486S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11486S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11486S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L11566S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11566S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11566S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L11575S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11575S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11575S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L11575S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11575S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11575S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L11615S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11615S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11615S0O0.localLedger at h
  simp at h
theorem linksP256L11615S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11615S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11615S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L11633S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11633S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11633S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L11652S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11652S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11652S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L11652S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11652S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11652S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L11676S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11676S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11676S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L11676S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11676S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11676S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L11739S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11739S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11739S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L11739S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11739S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11739S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0034
