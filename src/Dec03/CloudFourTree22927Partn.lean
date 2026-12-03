import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22927
def cn000 : Cut := ⟨22927,[(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(0,14148475504056880),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨27291966447084417,[0, 9, 2, 1, 5, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21208685564194064,[1, 3, 4, 12, 9, 6, 2, 7]⟩,(.cut 2 5 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9223860897279312,[1, 5, 4, 12, 9, 2, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5633805399024208,[0, 7, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4226965727321543,[0, 9, 2, 1, 4, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2495461793596838,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1976848209427554,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨22927,[(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(0,14148475504056880),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨44967028699692800,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨27090565338235136,[0, 2, 1, 4]⟩,.terminal⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨22927,[(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(0,14148475504056880),(0,5439393586742556),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 3 (2719696793371278) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 3 (2719696793371278) splitn00 arean000 arean001
def cn01 : Cut := ⟨22927,[(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(0,14148475504056880),(0,5439393586742556),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨44967028699692800,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨27090565338235136,[0, 2, 1, 4]⟩,.terminal⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨22927,[(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(0,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 4 (-1076360310941549) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 4 (-1076360310941549) splitn0 arean00 arean01
def cn1 : Cut := ⟨22927,[(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(0,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨32085365693655040,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨24352811369321728,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15619416974951168,[0, 2, 1, 5]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨22927,[(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(0,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-4305441243766195) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-4305441243766195) splitn arean0 arean1
end FifthStrict.CloudFourTree22927
