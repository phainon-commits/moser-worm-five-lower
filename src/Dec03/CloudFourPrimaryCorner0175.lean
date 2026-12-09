import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0175
def c837 : Cut := ⟨837,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8596148871279454,-4305441243766195),(-679924198342820,0),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]⟩
def f837 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 2, 8, 1, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t837 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) .done .done)))))
def c844 : Cut := ⟨844,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-3846788172531320,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f844 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t844 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,1) .done .done)) .done)))
def c881 : Cut := ⟨881,[(60131020892241743,61310060517579817),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-2039772595028460,-1359848396685640),(-3229080932824647,-2959990855089260),(-4759469388399738,-4079545190056918),(-4439986282633889,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f881 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t881 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done)) .done)
def c923 : Cut := ⟨923,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2436680865012121),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f923 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t923 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done)) .done)
def c937 : Cut := ⟨937,[(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-1076360310941549,-807270233206162),(-10878787173485114,-9518938776799475),(-2152720621883098,-1336620090815557),(-4079545190056918,-2719696793371279),(-732473369730882,0)]⟩
def f937 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t937 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) (.branch (1,3) .done .done) .done))) .done)
def c985 : Cut := ⟨985,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3202353330044097),(-2719696793371279,-1359848396685640),(0,1076360310941548)]⟩
def f985 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t985 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done) .done)
def c1044 : Cut := ⟨1044,[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,7293787122397348),(-21757574346970227,-16318180760227671),(11301783264886259,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f1044 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t1044 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)))
def c1129 : Cut := ⟨1129,[(58951981266903670,61310060517579817),(334257733783343802,334699873642845579),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1129 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t1129 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)))
def cuts : List Cut := [c837,c844,c881,c923,c937,c985,c1044,c1129]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f837,t837,c837.box),(f844,t844,c844.box),(f881,t881,c881.box),(f923,t923,c923.box),(f937,t937,c937.box),(f985,t985,c985.box),(f1044,t1044,c1044.box),(f1129,t1129,c1129.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check837 : FifthStrict.CornerKernel.rawCheck f837 t837 c837.box = true := check_of_batch batchCheckOK 0 rfl
theorem area837 : StrictCut c837 := physical c837 f837 t837 check837
theorem check844 : FifthStrict.CornerKernel.rawCheck f844 t844 c844.box = true := check_of_batch batchCheckOK 1 rfl
theorem area844 : StrictCut c844 := physical c844 f844 t844 check844
theorem check881 : FifthStrict.CornerKernel.rawCheck f881 t881 c881.box = true := check_of_batch batchCheckOK 2 rfl
theorem area881 : StrictCut c881 := physical c881 f881 t881 check881
theorem check923 : FifthStrict.CornerKernel.rawCheck f923 t923 c923.box = true := check_of_batch batchCheckOK 3 rfl
theorem area923 : StrictCut c923 := physical c923 f923 t923 check923
theorem check937 : FifthStrict.CornerKernel.rawCheck f937 t937 c937.box = true := check_of_batch batchCheckOK 4 rfl
theorem area937 : StrictCut c937 := physical c937 f937 t937 check937
theorem check985 : FifthStrict.CornerKernel.rawCheck f985 t985 c985.box = true := check_of_batch batchCheckOK 5 rfl
theorem area985 : StrictCut c985 := physical c985 f985 t985 check985
theorem check1044 : FifthStrict.CornerKernel.rawCheck f1044 t1044 c1044.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1044 : StrictCut c1044 := physical c1044 f1044 t1044 check1044
theorem check1129 : FifthStrict.CornerKernel.rawCheck f1129 t1129 c1129.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1129 : StrictCut c1129 := physical c1129 f1129 t1129 check1129
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area837
  · exact area844
  · exact area881
  · exact area923
  · exact area937
  · exact area985
  · exact area1044
  · exact area1129
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0175
