import Dec03.CloudFourTree14342Partn00
import Dec03.CloudFourTree14342Partn01
import Dec03.CloudFourTree14342Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14342
def cn0 : Cut := ⟨14342,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(7819128280942424,8159090380113834),(-9687242798473938,-9149062643003164),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
theorem splitn0 : WormCoverage.split cn0.box 4 (-7265432098855454) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 4 (-7265432098855454) splitn0 arean00 arean01
def cn : Cut := ⟨14342,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(7819128280942424,8159090380113834),(-9687242798473938,-9149062643003164),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
theorem splitn : WormCoverage.split cn.box 7 (3059658892542687) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (3059658892542687) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree14342
