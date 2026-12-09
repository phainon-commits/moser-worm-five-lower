import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0907
def c18332 : Cut := ⟨18332,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f18332 : AnnotatedLeaf := [⟨⟨3006939043735947,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨143349792311985,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4896796084584475,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9659485060329022,[2, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9644215263518851,[0, 9, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨19849317111253738,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15962000072898192,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8895491609295724,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18332 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) (.branch (2,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) .done))
def c31454 : Cut := ⟨31454,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31454 : AnnotatedLeaf := [⟨⟨14484346510099691,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6789762712425640,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3723422984911847,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6432170055825804,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2777210432298199,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3928384758724757,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12270179779278734,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21652116804363259,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31454 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) (.branch (1,0) (.branch (2,0) .done .done) .done) (.branch (2,3) .done .done)))
def c4914 : Cut := ⟨4914,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4914 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4914 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done)))
def c15283 : Cut := ⟨15283,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,17678029156913308),(-7469389317339957,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15283 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t15283 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done) .done))
def c18832 : Cut := ⟨18832,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(11558711371827932,12238635570170752),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f18832 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t18832 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done)))) .done)
def c28392 : Cut := ⟨28392,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f28392 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t28392 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (0,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))) .done) .done)
def c32721 : Cut := ⟨32721,[(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f32721 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 9, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32721 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) (.branch (0,3) (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done) .done))
def c34849 : Cut := ⟨34849,[(61310060517579817,63668139768255964),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]⟩
def f34849 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩]
def t34849 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (2,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done)) .done)
def cuts : List Cut := [c18332,c31454,c4914,c15283,c18832,c28392,c32721,c34849]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18332,t18332,c18332.box),(f31454,t31454,c31454.box),(f4914,t4914,c4914.box),(f15283,t15283,c15283.box),(f18832,t18832,c18832.box),(f28392,t28392,c28392.box),(f32721,t32721,c32721.box),(f34849,t34849,c34849.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18332 : FifthStrict.CornerKernel.rawCheck f18332 t18332 c18332.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18332 : StrictCut c18332 := physical c18332 f18332 t18332 check18332
theorem check31454 : FifthStrict.CornerKernel.rawCheck f31454 t31454 c31454.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31454 : StrictCut c31454 := physical c31454 f31454 t31454 check31454
theorem check4914 : FifthStrict.CornerKernel.rawCheck f4914 t4914 c4914.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4914 : StrictCut c4914 := physical c4914 f4914 t4914 check4914
theorem check15283 : FifthStrict.CornerKernel.rawCheck f15283 t15283 c15283.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15283 : StrictCut c15283 := physical c15283 f15283 t15283 check15283
theorem check18832 : FifthStrict.CornerKernel.rawCheck f18832 t18832 c18832.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18832 : StrictCut c18832 := physical c18832 f18832 t18832 check18832
theorem check28392 : FifthStrict.CornerKernel.rawCheck f28392 t28392 c28392.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28392 : StrictCut c28392 := physical c28392 f28392 t28392 check28392
theorem check32721 : FifthStrict.CornerKernel.rawCheck f32721 t32721 c32721.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32721 : StrictCut c32721 := physical c32721 f32721 t32721 check32721
theorem check34849 : FifthStrict.CornerKernel.rawCheck f34849 t34849 c34849.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34849 : StrictCut c34849 := physical c34849 f34849 t34849 check34849
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18332
  · exact area31454
  · exact area4914
  · exact area15283
  · exact area18832
  · exact area28392
  · exact area32721
  · exact area34849
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0907
