import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27835
def cn0 : Cut := ⟨27835,[(0,4716158501352293),(113187804032455044,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(4305441243766194,8388402143924494),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨34066725995067136,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨37990868042860800,[9, 3, 1, 4, 12]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨27835,[(0,4716158501352293),(113187804032455044,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(8388402143924494,12471363044082795),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨17214892698206191,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38502798673656153,[9, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16339902666065591,[0, 9, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨27835,[(0,4716158501352293),(113187804032455044,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(4305441243766194,12471363044082795),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]⟩
theorem splitn : WormCoverage.split cn.box 4 (8388402143924494) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 4 (8388402143924494) splitn arean0 arean1
end FifthStrict.CloudFourTree27835
