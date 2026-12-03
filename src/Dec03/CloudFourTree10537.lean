import Dec03.CloudFourTree10537Partn0
import Dec03.CloudFourTree10537Partn10
import Dec03.CloudFourTree10537Partn11
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree10537
def cn1 : Cut := ⟨10537,[(9432317002704587,14148475504056880),(424454265121706416,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-10878787173485114),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-14958332363542032) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-14958332363542032) splitn1 arean10 arean11
def cn : Cut := ⟨10537,[(9432317002704587,14148475504056880),(424454265121706416,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-10878787173485114),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 6 (12916323731298582) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (12916323731298582) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree10537
