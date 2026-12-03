import Dec03.CloudFourTree19355Partn0
import Dec03.CloudFourTree19355Partn10
import Dec03.CloudFourTree19355Partn11
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19355
def cn1 : Cut := ⟨19355,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(5305678314021330,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(439979345739945,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (15069044353181679) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (15069044353181679) splitn1 arean10 arean11
def cn : Cut := ⟨19355,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(439979345739945,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 2 (5305678314021330) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (5305678314021330) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree19355
