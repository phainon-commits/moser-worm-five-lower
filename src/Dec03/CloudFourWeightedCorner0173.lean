import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0173
def c28085 : Cut := ⟨28085,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(0,1076360310941548)]⟩
def f28085 : AnnotatedLeaf := [⟨⟨18300232250055994,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2179727664013324,[2, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨29087943956939125,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9145897729357828,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13343792437561663,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28085 : CornerProof.Search := (.branch (2,1) .done .done)
def c28099 : Cut := ⟨28099,[(66026219018932111,75458536021636699),(332489174345336692,336026293221350912),(0,14148475504056880),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f28099 : AnnotatedLeaf := [⟨⟨47317435584863264,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨563009689729779,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨285140114458941,[9, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨10437031762604352,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨13454976886271598,[0, 2, 7, 1, 5]⟩,.terminal⟩]
def t28099 : CornerProof.Search := (.branch (0,3) .done .done)
def c28113 : Cut := ⟨28113,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f28113 : AnnotatedLeaf := [⟨⟨10175857201136999,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11779962719126314,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10495676473593434,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22809671064559353,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16796426579511833,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28113 : CornerProof.Search := (.branch (1,3) .done .done)
def c28126 : Cut := ⟨28126,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f28126 : AnnotatedLeaf := [⟨⟨15602562830266327,[2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3892630425117345,[2, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19620432164192997,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18713508727483655,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14228459890867610,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28126 : CornerProof.Search := (.branch (0,3) .done .done)
def c28136 : Cut := ⟨28136,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(0,10611356628042660),(0,679924198342819),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28136 : AnnotatedLeaf := [⟨⟨11333711048055743,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4407271234220742,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6132610843932703,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14687956237897051,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨35496044673821694,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t28136 : CornerProof.Search := (.branch (2,0) .done .done)
def c28169 : Cut := ⟨28169,[(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28169 : AnnotatedLeaf := [⟨⟨8551516694314253,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨24405160031916366,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14463550313667232,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22308293699033398,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨2329073298996684,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t28169 : CornerProof.Search := (.branch (1,3) .done .done)
def c28248 : Cut := ⟨28248,[(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28248 : AnnotatedLeaf := [⟨⟨1054215931429782,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3321076430787304,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16692209320966807,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨26002322560142184,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24987769794601856,[0, 9, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t28248 : CornerProof.Search := (.branch (1,1) .done .done)
def c28303 : Cut := ⟨28303,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(6119317785085375,6799241983428195),(-4843621399236970,-4574531321501583),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28303 : AnnotatedLeaf := [⟨⟨18949889322555927,[0, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6686871660319358,[0, 9, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12100943343825858,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13127981961030702,[0, 9, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21191907750196090,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28303 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c28085,c28099,c28113,c28126,c28136,c28169,c28248,c28303]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28085,t28085,c28085.box),(f28099,t28099,c28099.box),(f28113,t28113,c28113.box),(f28126,t28126,c28126.box),(f28136,t28136,c28136.box),(f28169,t28169,c28169.box),(f28248,t28248,c28248.box),(f28303,t28303,c28303.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28085 : FifthStrict.CornerKernel.rawCheck f28085 t28085 c28085.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28085 : StrictCut c28085 := physical c28085 f28085 t28085 check28085
theorem check28099 : FifthStrict.CornerKernel.rawCheck f28099 t28099 c28099.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28099 : StrictCut c28099 := physical c28099 f28099 t28099 check28099
theorem check28113 : FifthStrict.CornerKernel.rawCheck f28113 t28113 c28113.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28113 : StrictCut c28113 := physical c28113 f28113 t28113 check28113
theorem check28126 : FifthStrict.CornerKernel.rawCheck f28126 t28126 c28126.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28126 : StrictCut c28126 := physical c28126 f28126 t28126 check28126
theorem check28136 : FifthStrict.CornerKernel.rawCheck f28136 t28136 c28136.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28136 : StrictCut c28136 := physical c28136 f28136 t28136 check28136
theorem check28169 : FifthStrict.CornerKernel.rawCheck f28169 t28169 c28169.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28169 : StrictCut c28169 := physical c28169 f28169 t28169 check28169
theorem check28248 : FifthStrict.CornerKernel.rawCheck f28248 t28248 c28248.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28248 : StrictCut c28248 := physical c28248 f28248 t28248 check28248
theorem check28303 : FifthStrict.CornerKernel.rawCheck f28303 t28303 c28303.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28303 : StrictCut c28303 := physical c28303 f28303 t28303 check28303
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28085
  · exact area28099
  · exact area28113
  · exact area28126
  · exact area28136
  · exact area28169
  · exact area28248
  · exact area28303
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0173
