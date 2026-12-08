import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0332Block0000
import Cloud.Route.Crop.Target0332
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0332Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((332,34,0,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,2719696793371278),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8041292426820482),(-5439393586742557,0),(-2152720621883098,0)]),((332,34,11,0),[(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]),((332,34,12,0),[(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(1625559513692602,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]),((332,164,0,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-5439393586742557,0),(4381766809098988,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((332,164,1,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(3955300423968975,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]),((332,164,2,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,13704720999762301),(-10878787173485114,0),(-2152720621883098,0)]),((332,499,1,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(3753947727220972,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((332,621,1,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(3968696651276566,8610882487532388),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((332,627,0,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(7534522176590839,8072702332061613),(-2719696793371279,0),(5804755132128406,8610882487532388),(-2719696793371279,-1359848396685640),(-269090077735388,0)]),((332,627,1,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(4891188058213285,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((332,630,1,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(3968695930700626,8610882487532388),(-1359848396685640,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0332.rows batchQueries = true := by native_decide
theorem linksP332L34S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P332L34S0O0.localLedger k = some b → Target0332.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P332L34S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP332L34S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P332L34S11O0.localLedger k = some b → Target0332.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P332L34S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP332L34S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P332L34S12O0.localLedger k = some b → Target0332.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P332L34S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP332L164S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P332L164S0O0.localLedger k = some b → Target0332.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P332L164S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP332L164S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P332L164S1O0.localLedger k = some b → Target0332.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P332L164S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP332L164S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P332L164S2O0.localLedger k = some b → Target0332.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P332L164S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP332L499S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P332L499S1O0.localLedger k = some b → Target0332.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P332L499S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP332L621S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P332L621S1O0.localLedger k = some b → Target0332.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P332L621S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP332L627S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P332L627S0O0.localLedger k = some b → Target0332.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P332L627S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP332L627S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P332L627S1O0.localLedger k = some b → Target0332.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P332L627S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP332L630S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P332L630S1O0.localLedger k = some b → Target0332.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P332L630S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0332Block0000
