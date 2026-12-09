import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0627
def c30023 : Cut := ⟨30023,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f30023 : AnnotatedLeaf := [⟨⟨17584958451561213,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3699295861195688,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11769296609941632,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9568330690661568,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8741748589907678,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨20693963834660154,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t30023 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def c30034 : Cut := ⟨30034,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f30034 : AnnotatedLeaf := [⟨⟨10244376839365259,[2, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10908837568099532,[2, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12690685895977540,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨952709695745246,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨24122469347131536,[2, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13138514691608820,[4, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30034 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done))
def c30116 : Cut := ⟨30116,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f30116 : AnnotatedLeaf := [⟨⟨2780022981534290,[9, 6, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨17437526469869318,[9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨22271385727272669,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23845657169119138,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨317361964701915,[0, 2, 7, 1, 8, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5405639725430603,[0, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30116 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c30380 : Cut := ⟨30380,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f30380 : AnnotatedLeaf := [⟨⟨15680441277525228,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11608074072741969,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1601286839482045,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6474230702645518,[0, 6, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨23402297554394918,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13291263591138254,[0, 2, 1, 8, 5]⟩,.terminal⟩]
def t30380 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done)
def c30619 : Cut := ⟨30619,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f30619 : AnnotatedLeaf := [⟨⟨9305277877079777,[2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5393126553139181,[9, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27148720303324087,[9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7970639299377307,[2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17877461032528379,[2, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4362368972479203,[9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30619 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) .done (.branch (0,3) .done .done)))
def c30918 : Cut := ⟨30918,[(63668139768255964,66026219018932111),(208247873825337209,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,8839014578456653),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f30918 : AnnotatedLeaf := [⟨⟨9941133757957770,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7417842333566330,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28558885399623538,[0, 9, 8, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨9721807951920994,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14783866033699172,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1634058561160129,[0, 9, 7, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t30918 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c30985 : Cut := ⟨30985,[(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-11743869574675874),(-6231709347170057,-4305441243766195),(-20886924055488155,-10878787173485114),(-11324533288475915,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f30985 : AnnotatedLeaf := [⟨⟨505085255450658,[2, 1, 6, 10, 11]⟩,.terminal⟩,⟨⟨2219831317975133,[8, 5, 1, 9, 6, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1342829581924182,[10, 7, 2, 1, 6]⟩,.terminal⟩,⟨⟨10495005761508129,[2, 1, 10, 11, 0]⟩,.terminal⟩,⟨⟨413907539122736,[8, 1, 9, 6, 10, 11]⟩,.terminal⟩,⟨⟨57080934581947095,[2, 1, 9, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t30985 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def c30986 : Cut := ⟨30986,[(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6383986498922589,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-3828984902772368),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f30986 : AnnotatedLeaf := [⟨⟨505085255450658,[2, 1, 6, 10, 11]⟩,.terminal⟩,⟨⟨2219831317975133,[8, 5, 1, 9, 6, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1342829581924182,[10, 7, 2, 1, 6]⟩,.terminal⟩,⟨⟨10495005761508129,[2, 1, 10, 11, 0]⟩,.terminal⟩,⟨⟨413907539122736,[8, 1, 9, 6, 10, 11]⟩,.terminal⟩,⟨⟨57080934581947095,[2, 1, 9, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t30986 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def cuts : List Cut := [c30023,c30034,c30116,c30380,c30619,c30918,c30985,c30986]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30023,t30023,c30023.box),(f30034,t30034,c30034.box),(f30116,t30116,c30116.box),(f30380,t30380,c30380.box),(f30619,t30619,c30619.box),(f30918,t30918,c30918.box),(f30985,t30985,c30985.box),(f30986,t30986,c30986.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30023 : FifthStrict.CornerKernel.rawCheck f30023 t30023 c30023.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30023 : StrictCut c30023 := physical c30023 f30023 t30023 check30023
theorem check30034 : FifthStrict.CornerKernel.rawCheck f30034 t30034 c30034.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30034 : StrictCut c30034 := physical c30034 f30034 t30034 check30034
theorem check30116 : FifthStrict.CornerKernel.rawCheck f30116 t30116 c30116.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30116 : StrictCut c30116 := physical c30116 f30116 t30116 check30116
theorem check30380 : FifthStrict.CornerKernel.rawCheck f30380 t30380 c30380.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30380 : StrictCut c30380 := physical c30380 f30380 t30380 check30380
theorem check30619 : FifthStrict.CornerKernel.rawCheck f30619 t30619 c30619.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30619 : StrictCut c30619 := physical c30619 f30619 t30619 check30619
theorem check30918 : FifthStrict.CornerKernel.rawCheck f30918 t30918 c30918.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30918 : StrictCut c30918 := physical c30918 f30918 t30918 check30918
theorem check30985 : FifthStrict.CornerKernel.rawCheck f30985 t30985 c30985.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30985 : StrictCut c30985 := physical c30985 f30985 t30985 check30985
theorem check30986 : FifthStrict.CornerKernel.rawCheck f30986 t30986 c30986.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30986 : StrictCut c30986 := physical c30986 f30986 t30986 check30986
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30023
  · exact area30034
  · exact area30116
  · exact area30380
  · exact area30619
  · exact area30918
  · exact area30985
  · exact area30986
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0627
