import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0863
def c10780 : Cut := ⟨10780,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10780 : AnnotatedLeaf := [⟨⟨24940148635144298,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2380256523908435,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14436534956013605,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12466673739568914,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17833980183292681,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10780 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)))
def c10805 : Cut := ⟨10805,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f10805 : AnnotatedLeaf := [⟨⟨27522042294444809,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨583013165502074,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨20881904091141908,[0, 9, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8627763636260435,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14442870850578707,[0, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t10805 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)) .done)
def c10946 : Cut := ⟨10946,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-14958332363542032,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10946 : AnnotatedLeaf := [⟨⟨1695824603021243,[6, 2, 10, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2764634503086715,[2, 10, 1, 5, 4, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3078370241108904,[9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨63449370619730735,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1069394070980337,[6, 2, 1, 8, 12, 0]⟩,.terminal⟩]
def t10946 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (2,1) .done .done)))) .done)
def c10994 : Cut := ⟨10994,[(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10994 : AnnotatedLeaf := [⟨⟨22539338691363414,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1610351900975734,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23593928312421287,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12046049712526527,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12267925420640972,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t10994 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (1,1) .done .done) .done))) .done)
def c11080 : Cut := ⟨11080,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11080 : AnnotatedLeaf := [⟨⟨1353802944689842,[4, 0, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20368834926329441,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨7270292239458122,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨11487234868242725,[5, 6, 10, 1, 7, 4, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31577429059207804,[5, 6, 10, 1, 7, 4, 0]⟩,(.rotate 6 .terminal)⟩]
def t11080 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done))
def c11084 : Cut := ⟨11084,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11084 : AnnotatedLeaf := [⟨⟨24786202798569184,[4, 0, 5, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31007700792030532,[5, 10, 1, 7, 4, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨1857253213331780,[4, 0, 5, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨13891774443434228,[0, 5, 6, 1, 7, 12]⟩,.terminal⟩,⟨⟨514662790562209,[5, 10, 1, 7, 12, 0]⟩,(.rotate 5 .terminal)⟩]
def t11084 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done))
def c11132 : Cut := ⟨11132,[(63668139768255964,64847179393594037),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f11132 : AnnotatedLeaf := [⟨⟨12124639928095435,[0, 2, 10, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4622508857501611,[0, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21654659623149690,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14951910713799672,[0, 9, 8, 5, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18703874915381526,[0, 9, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11132 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)))
def c11220 : Cut := ⟨11220,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f11220 : AnnotatedLeaf := [⟨⟨41368835721549584,[2, 7, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4237256961580586,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10481698741501957,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9044731173171587,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6925071440124219,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11220 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (1,1) (.branch (0,0) .done (.branch (2,1) .done .done)) .done) .done) .done)
def cuts : List Cut := [c10780,c10805,c10946,c10994,c11080,c11084,c11132,c11220]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10780,t10780,c10780.box),(f10805,t10805,c10805.box),(f10946,t10946,c10946.box),(f10994,t10994,c10994.box),(f11080,t11080,c11080.box),(f11084,t11084,c11084.box),(f11132,t11132,c11132.box),(f11220,t11220,c11220.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10780 : FifthStrict.CornerKernel.rawCheck f10780 t10780 c10780.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10780 : StrictCut c10780 := physical c10780 f10780 t10780 check10780
theorem check10805 : FifthStrict.CornerKernel.rawCheck f10805 t10805 c10805.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10805 : StrictCut c10805 := physical c10805 f10805 t10805 check10805
theorem check10946 : FifthStrict.CornerKernel.rawCheck f10946 t10946 c10946.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10946 : StrictCut c10946 := physical c10946 f10946 t10946 check10946
theorem check10994 : FifthStrict.CornerKernel.rawCheck f10994 t10994 c10994.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10994 : StrictCut c10994 := physical c10994 f10994 t10994 check10994
theorem check11080 : FifthStrict.CornerKernel.rawCheck f11080 t11080 c11080.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11080 : StrictCut c11080 := physical c11080 f11080 t11080 check11080
theorem check11084 : FifthStrict.CornerKernel.rawCheck f11084 t11084 c11084.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11084 : StrictCut c11084 := physical c11084 f11084 t11084 check11084
theorem check11132 : FifthStrict.CornerKernel.rawCheck f11132 t11132 c11132.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11132 : StrictCut c11132 := physical c11132 f11132 t11132 check11132
theorem check11220 : FifthStrict.CornerKernel.rawCheck f11220 t11220 c11220.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11220 : StrictCut c11220 := physical c11220 f11220 t11220 check11220
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10780
  · exact area10805
  · exact area10946
  · exact area10994
  · exact area11080
  · exact area11084
  · exact area11132
  · exact area11220
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0863
