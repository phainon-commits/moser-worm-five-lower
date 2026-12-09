import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0554
def c30493 : Cut := ⟨30493,[(16506554754733027,18864634005409174),(7074237752028440,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4002572367385678),(-10878787173485114,0),(0,4305441243766194)]⟩
def f30493 : AnnotatedLeaf := [⟨⟨30366530333034947,[2, 6, 10, 1, 7, 8, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19802541592404905,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨758079685048685,[2, 5, 1, 4, 9]⟩,.terminal⟩,⟨⟨21130442427439398,[2, 5, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t30493 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
def c30495 : Cut := ⟨30495,[(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,14148475504056880),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f30495 : AnnotatedLeaf := [⟨⟨30748052894497040,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7356192089954544,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨6275148757057514,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27678200296418836,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30495 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (0,0) .done .done)))
def c30558 : Cut := ⟨30558,[(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(339962099171409,679924198342819),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f30558 : AnnotatedLeaf := [⟨⟨22649051588972268,[0, 9, 2, 5, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3212907533785238,[0, 8, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14072087619759849,[0, 9, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32123547295410578,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t30558 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
def c30693 : Cut := ⟨30693,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,10611356628042660),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30693 : AnnotatedLeaf := [⟨⟨18544831536844958,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3269113177710762,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16302050667802279,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33941598655569934,[7, 12, 0, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30693 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (1,1) .done .done) .done) .done)
def c30824 : Cut := ⟨30824,[(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30824 : AnnotatedLeaf := [⟨⟨12419835103351671,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10930182695708412,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨20360493775776886,[0, 9, 8, 10, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28347082463090965,[0, 9, 8, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30824 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (1,3) .done .done)))
def c30932 : Cut := ⟨30932,[(70742377520284405,75458536021636699),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f30932 : AnnotatedLeaf := [⟨⟨976803881694084,[0, 2, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨14086086536783974,[0, 2, 3, 6, 12]⟩,.terminal⟩,⟨⟨22884875557844106,[0, 7, 8, 11, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨34109828061605771,[0, 9, 8, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30932 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)
def c30939 : Cut := ⟨30939,[(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]⟩
def f30939 : AnnotatedLeaf := [⟨⟨36021863709323232,[2, 5, 12, 1, 4, 7, 11, 0]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7096625655606560,[2, 5, 12, 1, 9, 4, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16025970066696491,[2, 3, 12, 1, 9, 6, 4, 7]⟩,(.cut 0 5 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12913134606301651,[2, 3, 1, 9, 4, 11]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t30939 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done .done)))
def c30999 : Cut := ⟨30999,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-9518938776799475,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f30999 : AnnotatedLeaf := [⟨⟨19850719496148904,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18811723425616624,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10546989767171753,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22848161348990653,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30999 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) .done .done)))
def cuts : List Cut := [c30493,c30495,c30558,c30693,c30824,c30932,c30939,c30999]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30493,t30493,c30493.box),(f30495,t30495,c30495.box),(f30558,t30558,c30558.box),(f30693,t30693,c30693.box),(f30824,t30824,c30824.box),(f30932,t30932,c30932.box),(f30939,t30939,c30939.box),(f30999,t30999,c30999.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30493 : FifthStrict.CornerKernel.rawCheck f30493 t30493 c30493.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30493 : StrictCut c30493 := physical c30493 f30493 t30493 check30493
theorem check30495 : FifthStrict.CornerKernel.rawCheck f30495 t30495 c30495.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30495 : StrictCut c30495 := physical c30495 f30495 t30495 check30495
theorem check30558 : FifthStrict.CornerKernel.rawCheck f30558 t30558 c30558.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30558 : StrictCut c30558 := physical c30558 f30558 t30558 check30558
theorem check30693 : FifthStrict.CornerKernel.rawCheck f30693 t30693 c30693.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30693 : StrictCut c30693 := physical c30693 f30693 t30693 check30693
theorem check30824 : FifthStrict.CornerKernel.rawCheck f30824 t30824 c30824.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30824 : StrictCut c30824 := physical c30824 f30824 t30824 check30824
theorem check30932 : FifthStrict.CornerKernel.rawCheck f30932 t30932 c30932.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30932 : StrictCut c30932 := physical c30932 f30932 t30932 check30932
theorem check30939 : FifthStrict.CornerKernel.rawCheck f30939 t30939 c30939.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30939 : StrictCut c30939 := physical c30939 f30939 t30939 check30939
theorem check30999 : FifthStrict.CornerKernel.rawCheck f30999 t30999 c30999.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30999 : StrictCut c30999 := physical c30999 f30999 t30999 check30999
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30493
  · exact area30495
  · exact area30558
  · exact area30693
  · exact area30824
  · exact area30932
  · exact area30939
  · exact area30999
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0554
