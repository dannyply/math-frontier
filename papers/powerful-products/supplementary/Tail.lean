import MorePrimes
import Soundness
namespace E137Cert
set_option maxRecDepth 4096
def Tail : List ℕ := [9932903,
  9935993,
  9937015,
  9939917,
  9940757,
  9945265,
  9949555,
  9952681,
  9952735,
  9957419,
  9960641,
  9964097,
  9967843,
  9968195,
  9977695,
  9982205,
  9982949,
  9983953,
  9991009,
  9994133,
  9997271,
  9997315,
  10002281,
  10009681,
  10013959,
  10016695,
  10024709,
  10028713,
  10030499,
  10041073,
  10045255,
  10045397,
  10052621,
  10053737,
  10057981,
  10059023,
  10061539,
  10062373,
  10065835,
  10066945,
  10069943,
  10071265,
  10077971,
  10078391,
  10078939,
  10084919,
  10085057,
  10085653,
  10089715,
  10094731,
  10098775,
  10111663,
  10118945,
  10123409,
  10124719,
  10126943,
  10135031,
  10135915,
  10142753,
  10143445,
  10148195,
  10149449,
  10155409,
  10159741,
  10160005,
  10163309,
  10163569,
  10169597,
  10169873,
  10175345,
  10182859,
  10185539,
  10187245,
  10191457,
  10197781,
  10200397,
  10200845,
  10201313,
  10203655,
  10213403,
  10216481,
  10216711,
  10217977,
  10222511,
  10222747,
  10224593,
  10226797,
  10227713,
  10228093,
  10228217,
  10229705,
  10233149,
  10235135,
  10237505,
  10237903,
  10246397,
  10247147,
  10252633,
  10260547,
  10270975,
  10283579,
  10283935,
  10287613,
  10299887,
  10309649,
  10309999,
  10312379,
  10312597,
  10312621,
  10313171,
  10325291,
  10342297,
  10350329,
  10351231,
  10352711,
  10357375,
  10363223,
  10370647,
  10371961,
  10375687,
  10377731,
  10378939,
  10387247,
  10390211,
  10395409,
  10399571,
  10402139,
  10402753,
  10409389,
  10413485,
  10414567,
  10414879,
  10414987,
  10419595,
  10422653,
  10424405,
  10438093,
  10438549,
  10448537,
  10451593,
  10453235,
  10457801,
  10462681,
  10464503,
  10474261,
  10485475,
  10486637,
  10489039,
  10496449,
  10497163,
  10498385,
  10507129,
  10509341,
  10511297,
  10516391,
  10524191,
  10527023,
  10528109,
  10528993,
  10530541,
  10535533,
  10537727]
theorem Tail_size : Tail.length = 162 := by decide +kernel
theorem Tail_hits : ∀ x ∈ Tail, Hit 11 (2*x^3 + 1) := by
  intro x hx
  simp only [Tail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨392002263260431551331, p392002263260431551331, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨392368217860577836663, p392368217860577836663, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨696149, p696149, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨193129583, p193129583, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2705137, p2705137, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨211250969, p211250969, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨72634979, p72634979, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨657247577787624158161, p657247577787624158161, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨657258275878449776917, p657258275878449776917, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨5921385623, p5921385623, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1976477425908375309443, p1976477425908375309443, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1978535448964781481347, p1978535448964781481347, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨384973, p384973, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨8879159, p8879159, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨48751, p48751, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1989341988451498530251, p1989341988451498530251, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨411119, p411119, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨92068139, p92068139, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨14009, p14009, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨8627617, p8627617, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨310559, p310559, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨666129810838262153917, p666129810838262153917, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨4784503, p4784503, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨140339, p140339, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨44343557, p44343557, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨670011244229353934917, p670011244229353934917, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2096630657910783419, p2096630657910783419, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨131211007, p131211007, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨46073, p46073, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨62233, p62233, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨41829461, p41829461, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2027362040372769571547, p2027362040372769571547, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨128287, p128287, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨27983, p27983, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨32173, p32173, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨27817, p27817, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨79194233, p79194233, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨135843847251898118549, p135843847251898118549, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨3047535391, p3047535391, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7517479247, p7517479247, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨4091959, p4091959, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨4984711, p4984711, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨369647, p369647, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2047404272381591860943, p2047404272381591860943, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨136509721, p136509721, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨70067, p70067, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨80147, p80147, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨20512181, p20512181, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1140239, p1140239, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨213287, p213287, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1337977411, p1337977411, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨137849913473494254833, p137849913473494254833, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨31771, p31771, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨537347, p537347, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1375110749, p1375110749, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨8457593, p8457593, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨269462357, p269462357, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨4184989, p4184989, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨262193479, p262193479, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨36587, p36587, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2090241214726961029751, p2090241214726961029751, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2091016176103966331699, p2091016176103966331699, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨698234008099972721953, p698234008099972721953, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨268999499, p268999499, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨19681, p19681, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨21940659233, p21940659233, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨699918480527744232673, p699918480527744232673, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨214040683, p214040683, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨4632697, p4632697, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨13241, p13241, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨17788489, p17788489, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2113401657487701491639, p2113401657487701491639, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨14918833, p14918833, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨705695860994457947329, p705695860994457947329, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨17144008727, p17144008727, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1708400303, p1708400303, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨20066087903, p20066087903, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨29629, p29629, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨709843, p709843, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨178033351, p178033351, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨55147, p55147, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨710954924844543355621, p710954924844543355621, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨711219250752706635889, p711219250752706635889, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨12659, p12659, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7243213, p7243213, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨427560995757236262343, p427560995757236262343, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨713062581404109309049, p713062581404109309049, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨103991, p103991, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨20549, p20549, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨293152103, p293152103, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨3433207, p3433207, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨17712200451334459619, p17712200451334459619, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2144424308601452170751, p2144424308601452170751, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨102202417, p102202417, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨143077639989011081777, p143077639989011081777, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨13109, p13109, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨248737, p248737, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2057529319, p2057529319, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨720145552894277791549, p720145552894277791549, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨722343480348122072917, p722343480348122072917, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨136038977, p136038977, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨39287263, p39287263, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨145171910511523794053, p145171910511523794053, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2185382071769121314207, p2185382071769121314207, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨22027, p22027, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨730608314741153953333, p730608314741153953333, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2193343202663720831879, p2193343202663720831879, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨4501459, p4501459, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨731165873153534306041, p731165873153534306041, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7591171604427607607, p7591171604427607607, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨88591, p88591, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨472543, p472543, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨37645823, p37645823, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨159869, p159869, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨994051, p994051, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨740726433028358072917, p740726433028358072917, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨445189099514598788227, p445189099514598788227, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨478365473, p478365473, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1081711, p1081711, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨6154233313462723789, p6154233313462723789, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨749043619, p749043619, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨739021, p739021, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨122557, p122557, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨673579, p673579, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨748916646556267601953, p748916646556267601953, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨48157, p48157, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨512429, p512429, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨211651897, p211651897, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨782458060306130233, p782458060306130233, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2258490577646405718251, p2258490577646405718251, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨29153, p29153, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨871850827, p871850827, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨186757, p186757, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨21587, p21587, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7555607407, p7555607407, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2265603063562592460251, p2265603063562592460251, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨17328239, p17328239, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨12107, p12107, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨113129251, p113129251, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨152225077774245149981, p152225077774245149981, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2284452526762317505751, p2284452526762317505751, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2287447398810651786803, p2287447398810651786803, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨4078073, p4078073, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨32633, p32633, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨23143, p23143, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2999413327, p2999413327, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2033951, p2033951, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨769335621636012244213, p769335621636012244213, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨770967269271769871233, p770967269271769871233, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨93114209, p93114209, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨33434669, p33434669, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨773323012017004071793, p773323012017004071793, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨17183, p17183, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨17491, p17491, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2326109581194875128943, p2326109581194875128943, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2331289242695666199743, p2331289242695666199743, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨639439, p639439, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2333893925219237598059, p2333893925219237598059, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨326023, p326023, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨778503897297767420281, p778503897297767420281, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨12834397, p12834397, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2340296187467006919167, p2340296187467006919167, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms Tail_hits
end E137Cert
