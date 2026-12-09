import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0209
def c28030 : Cut := ⟨28030,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f28030 : AnnotatedLeaf := [⟨⟨8884570641285500,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13186836239127114,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨27894770892024680,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11696186698496560,[0, 9, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5465602236196445,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4929627330797633,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28030 : CornerProof.Search := (.branch (1,0) .done .done)
def c28044 : Cut := ⟨28044,[(61310060517579817,63668139768255964),(332489174345336692,337794852659358022),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f28044 : AnnotatedLeaf := [⟨⟨7228367762152569,[5, 0, 9, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26636746224916935,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2051318797652321,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨937459786831029,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7955455259074680,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27248246207300399,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t28044 : CornerProof.Search := (.branch (2,3) .done .done)
def c28056 : Cut := ⟨28056,[(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1614540466412324,-1076360310941549)]⟩
def f28056 : AnnotatedLeaf := [⟨⟨4255207521316958,[2, 7, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨33845799919582160,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2034932974860623,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8421888973620471,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10941842983529696,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12557921665018025,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t28056 : CornerProof.Search := (.branch (1,0) .done .done)
def c28074 : Cut := ⟨28074,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-19037877553598949,-13598483966856393),(-4165293546818067,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f28074 : AnnotatedLeaf := [⟨⟨18252308617758813,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6506032031211696,[4, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13730317802719611,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5207557501297560,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7552802323507133,[4, 0, 6, 2, 10, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20808575761433121,[2, 1, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩]
def t28074 : CornerProof.Search := (.branch (0,0) .done .done)
def c28619 : Cut := ⟨28619,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f28619 : AnnotatedLeaf := [⟨⟨7943374090801655,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21855153033289284,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9162289111781489,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1443216044040585,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1598589150476329,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨30054972607538591,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t28619 : CornerProof.Search := (.branch (0,3) .done .done)
def c28677 : Cut := ⟨28677,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f28677 : AnnotatedLeaf := [⟨⟨3009536792058609,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1021654834066299,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34949668975835422,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9625241634317536,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13939650445661750,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9511841355988317,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t28677 : CornerProof.Search := (.branch (1,3) .done .done)
def c28742 : Cut := ⟨28742,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,14148475504056880),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,8159090380113834),(-4305441243766195,0)]⟩
def f28742 : AnnotatedLeaf := [⟨⟨2002863814659568,[0, 6, 2, 7, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4564333735357667,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12855011594711384,[0, 6, 2, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10958548023514619,[0, 9, 6, 2, 1, 4, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3196533457542969,[0, 6, 2, 7, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨38480303412141726,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩]
def t28742 : CornerProof.Search := (.branch (1,0) .done .done)
def c29386 : Cut := ⟨29386,[(2358079250676146,4716158501352293),(120262041784483484,134410517288540364),(0,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]⟩
def f29386 : AnnotatedLeaf := [⟨⟨8722982054231628,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8369787865944646,[2, 3, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2374345785964948,[0, 9, 8, 3, 1, 6, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1131137845410835,[0, 8, 3, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨10456708807601633,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨41002631678774242,[0, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t29386 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c28030,c28044,c28056,c28074,c28619,c28677,c28742,c29386]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28030,t28030,c28030.box),(f28044,t28044,c28044.box),(f28056,t28056,c28056.box),(f28074,t28074,c28074.box),(f28619,t28619,c28619.box),(f28677,t28677,c28677.box),(f28742,t28742,c28742.box),(f29386,t29386,c29386.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28030 : FifthStrict.CornerKernel.rawCheck f28030 t28030 c28030.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28030 : StrictCut c28030 := physical c28030 f28030 t28030 check28030
theorem check28044 : FifthStrict.CornerKernel.rawCheck f28044 t28044 c28044.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28044 : StrictCut c28044 := physical c28044 f28044 t28044 check28044
theorem check28056 : FifthStrict.CornerKernel.rawCheck f28056 t28056 c28056.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28056 : StrictCut c28056 := physical c28056 f28056 t28056 check28056
theorem check28074 : FifthStrict.CornerKernel.rawCheck f28074 t28074 c28074.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28074 : StrictCut c28074 := physical c28074 f28074 t28074 check28074
theorem check28619 : FifthStrict.CornerKernel.rawCheck f28619 t28619 c28619.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28619 : StrictCut c28619 := physical c28619 f28619 t28619 check28619
theorem check28677 : FifthStrict.CornerKernel.rawCheck f28677 t28677 c28677.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28677 : StrictCut c28677 := physical c28677 f28677 t28677 check28677
theorem check28742 : FifthStrict.CornerKernel.rawCheck f28742 t28742 c28742.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28742 : StrictCut c28742 := physical c28742 f28742 t28742 check28742
theorem check29386 : FifthStrict.CornerKernel.rawCheck f29386 t29386 c29386.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29386 : StrictCut c29386 := physical c29386 f29386 t29386 check29386
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28030
  · exact area28044
  · exact area28056
  · exact area28074
  · exact area28619
  · exact area28677
  · exact area28742
  · exact area29386
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0209
