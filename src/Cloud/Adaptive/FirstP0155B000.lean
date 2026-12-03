import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0155B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,10878787173485113),(0,8610882487532388)],⟨#[.corner [4,66076542456041984,5,4,0,2,1,3,0,654016113254400,5,4,2,12,1,10,0,3126357148090112,5,4,2,12,1,9,0,2200678320541440,5,4,2,12,9,3,0] [0],.corner [4,68149083860576000,5,4,0,2,1,3,0,744913389230336,5,4,2,12,1,10,0,1676518286913280,5,4,2,12,1,9,0,1487078501208320,5,4,2,12,9,3,0] [0]],[9,10,4,10,0,10,7]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 155) 155
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 155) checked
end FifthStrict.CloudAdaptive.FirstP0155B000
