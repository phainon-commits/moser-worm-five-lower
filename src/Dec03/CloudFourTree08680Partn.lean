import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree08680
def cn : Cut := ⟨8680,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12432908788448515),(-16226506206788857,-13598483966856393),(12947910177645108,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨20461395230603667,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨51596198807324268,[0, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree08680
