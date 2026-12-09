import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0673
def c13074 : Cut := ⟨13074,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f13074 : AnnotatedLeaf := [⟨⟨18526509596524122,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18677717557696319,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34853366883707493,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t13074 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) (.branch (2,0) (.branch (2,3) .done .done) .done))
def c13116 : Cut := ⟨13116,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f13116 : AnnotatedLeaf := [⟨⟨45838618720038081,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨26108429457033260,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨110545860856594,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t13116 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))))
def c13258 : Cut := ⟨13258,[(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(868727794873139,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]⟩
def f13258 : AnnotatedLeaf := [⟨⟨36079269112189488,[8, 1, 11, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13308954176111393,[9, 2, 1, 6, 7]⟩,.terminal⟩,⟨⟨22669370749627053,[9, 2, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t13258 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (1,3) .done .done) .done) .done))
def c13308 : Cut := ⟨13308,[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f13308 : AnnotatedLeaf := [⟨⟨1490061332999772,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15936126208491805,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨54631406496436358,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t13308 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (2,3) .done (.branch (0,0) .done .done)) .done) .done)
def c15285 : Cut := ⟨15285,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15285 : AnnotatedLeaf := [⟨⟨16785358028664449,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨39812270849745139,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15459965159518347,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t15285 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done .done))) .done)
def c15293 : Cut := ⟨15293,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7201647076901050,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-7265432098855454),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f15293 : AnnotatedLeaf := [⟨⟨7386382564501583,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨42528693159399453,[0, 9, 2, 7, 10, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22142518314026899,[0, 2, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t15293 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done .done)) .done))
def c15304 : Cut := ⟨15304,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15304 : AnnotatedLeaf := [⟨⟨22348450891827734,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22734294520474333,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨26974848625625867,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t15304 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done .done)) .done))
def c15462 : Cut := ⟨15462,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15462 : AnnotatedLeaf := [⟨⟨19532678729695834,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20044221786212629,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32480693522019471,[0, 9, 6, 2, 7, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t15462 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done)))
def cuts : List Cut := [c13074,c13116,c13258,c13308,c15285,c15293,c15304,c15462]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13074,t13074,c13074.box),(f13116,t13116,c13116.box),(f13258,t13258,c13258.box),(f13308,t13308,c13308.box),(f15285,t15285,c15285.box),(f15293,t15293,c15293.box),(f15304,t15304,c15304.box),(f15462,t15462,c15462.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13074 : FifthStrict.CornerKernel.rawCheck f13074 t13074 c13074.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13074 : StrictCut c13074 := physical c13074 f13074 t13074 check13074
theorem check13116 : FifthStrict.CornerKernel.rawCheck f13116 t13116 c13116.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13116 : StrictCut c13116 := physical c13116 f13116 t13116 check13116
theorem check13258 : FifthStrict.CornerKernel.rawCheck f13258 t13258 c13258.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13258 : StrictCut c13258 := physical c13258 f13258 t13258 check13258
theorem check13308 : FifthStrict.CornerKernel.rawCheck f13308 t13308 c13308.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13308 : StrictCut c13308 := physical c13308 f13308 t13308 check13308
theorem check15285 : FifthStrict.CornerKernel.rawCheck f15285 t15285 c15285.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15285 : StrictCut c15285 := physical c15285 f15285 t15285 check15285
theorem check15293 : FifthStrict.CornerKernel.rawCheck f15293 t15293 c15293.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15293 : StrictCut c15293 := physical c15293 f15293 t15293 check15293
theorem check15304 : FifthStrict.CornerKernel.rawCheck f15304 t15304 c15304.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15304 : StrictCut c15304 := physical c15304 f15304 t15304 check15304
theorem check15462 : FifthStrict.CornerKernel.rawCheck f15462 t15462 c15462.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15462 : StrictCut c15462 := physical c15462 f15462 t15462 check15462
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13074
  · exact area13116
  · exact area13258
  · exact area13308
  · exact area15285
  · exact area15293
  · exact area15304
  · exact area15462
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0673
