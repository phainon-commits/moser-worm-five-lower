import Dec03.CloudFourTree13378Partn00
import Dec03.CloudFourTree13378Partn01
import Dec03.CloudFourTree13378Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree13378
def cn0 : Cut := ⟨13378,[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8994405428919557,15377641808288212),(-10878787173485114,-5439393586742557),(0,8610882487532388)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (4305441243766194) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (4305441243766194) splitn0 arean00 arean01
def cn : Cut := ⟨13378,[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8994405428919557,15377641808288212),(-10878787173485114,0),(0,8610882487532388)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-5439393586742557) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree13378
