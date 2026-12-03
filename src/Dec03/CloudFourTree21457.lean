import Dec03.CloudFourTree21457Partn0
import Dec03.CloudFourTree21457Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21457
def cn : Cut := ⟨21457,[(0,4716158501352293),(113187804032455044,141484755040568805),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,2719696793371278),(8610882487532388,12790554406664784)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-16318180760227671) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-16318180760227671) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree21457
