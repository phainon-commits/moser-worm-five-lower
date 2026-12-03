import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree11451
def cn0 : Cut := ⟨11451,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨1048887129284377,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14753384475979280,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9620615834631293,[4, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15058113663569803,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14930395108831965,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16646197825631215,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1000 : Cut := ⟨11451,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,8842797190035550),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def fn1000 : AnnotatedLeaf := [⟨⟨1048887129284377,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14753384475979280,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9620615834631293,[4, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15058113663569803,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14930395108831965,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16646197825631215,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def tn1000 : CornerProof.Search := .done
theorem checkn1000 : CornerKernel.rawCheck fn1000 tn1000 cn1000.box = true := by decide +kernel
theorem arean1000 : StrictCut cn1000 := physical cn1000 fn1000 tn1000 checkn1000
def cn1001 : Cut := ⟨11451,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,8842797190035550),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def fn1001 : AnnotatedLeaf := [⟨⟨4796890804178688,[6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨46846909834207744,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨20413793399541504,[4, 6, 2, 7, 10, 1]⟩,.terminal⟩]
def tn1001 : CornerProof.Search := .done
theorem checkn1001 : CornerKernel.rawCheck fn1001 tn1001 cn1001.box = true := by decide +kernel
theorem arean1001 : StrictCut cn1001 := physical cn1001 fn1001 tn1001 checkn1001
def cn100 : Cut := ⟨11451,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,8842797190035550),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
theorem splitn100 : WormCoverage.split cn100.box 7 (-1359848396685640) = some (cn1000.box,cn1001.box) := by decide +kernel
theorem arean100 : StrictCut cn100 :=
  CloudFourSplit.join cn100 cn1000 cn1001 7 (-1359848396685640) splitn100 arean1000 arean1001
def cn101 : Cut := ⟨11451,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,8842797190035550),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨1048887129284377,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14753384475979280,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9620615834631293,[4, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15058113663569803,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14930395108831965,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16646197825631215,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨11451,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,8842797190035550),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn10 : WormCoverage.split cn10.box 8 (-2152720621883098) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 8 (-2152720621883098) splitn10 arean100 arean101
def cn11 : Cut := ⟨11451,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(8842797190035550,14148475504056880),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨1048887129284377,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14753384475979280,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9620615834631293,[4, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15058113663569803,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14930395108831965,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16646197825631215,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨11451,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (8842797190035550) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (8842797190035550) splitn1 arean10 arean11
def cn : Cut := ⟨11451,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree11451
